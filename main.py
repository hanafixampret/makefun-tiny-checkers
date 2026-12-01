import json,os,sys,urllib.request as u
E=os.environ.get("MAKEFUN_ENV_URL") or sys.exit("no env")
A=Exception
M=2**64-1;FA=0x1000100010001;FH=FA<<15
RK=[sum(1<<r*8+f for f in range(r%2,8,2))for r in range(8)]
CE=0x1818000000
AD=[0,0,2,4,7,11,16,0]
NB=18000;TT={};N=[0];K=[0]*32
def nm(p):return chr(p%8+97)+str(p//8+1)
def po(p):
 q=p.split()[0];B=[0,0,0,0]
 for i,h in enumerate(q):
  if h!='.':
   r=i//4;f=(i%4)*2+r%2;B["bBwW".find(h)]|=1<<r*8+f
 return tuple(B)
def jp(B,s,q,k,pa,cp):
 a,b,c,d=B if s==0 else(B[2],B[3],B[0],B[1])
 e=c|d;o=e|a|b;r,f=q//8,q%8;v=[]
 ds=[1,-1]if k else[1]
 if s:ds=[-x for x in ds]
 for dr in ds:
  for df in(-1,1):
   r2,f2=r+2*dr,f+2*df
   if 0<=r2<8 and 0<=f2<8:
    m1=1<<((r+dr)*8+f+df);j2=r2*8+f2;m2=1<<j2
    if e&m1 and not o&m2:
     x,y,z,w=a,b,c&~m1,d&~m1
     if k:y=y&~(1<<q)|m2;cr=0
     else:
      x&=~(1<<q);cr=(j2>=56)if s==0 else(j2<8)
      if cr:y|=m2
      else:x|=m2
     G=(x,y,z,w)if s==0 else(z,w,x,y)
     if cr:v.append((pa+(j2,),cp|m1))
     else:
      t=jp(G,s,j2,k,pa+(j2,),cp|m1)
      v+=t if t else[(pa+(j2,),cp|m1)]
 return v
def gn(B,s,c=0):
 a,b,d,e=B if s==0 else(B[2],B[3],B[0],B[1])
 o=a|b|d|e;cp=[]
 x=a|b
 while x:
  l=x&-x;q=l.bit_length()-1;x^=l
  cp+=jp(B,s,q,bool(b>>q&1),(q,),0)
 if cp:return sorted(cp,key=lambda m:-m[1].bit_count())
 if c:return[]
 mv=[]
 ds=[(7,FA),(9,FH)]if s==0 else[(-9,FA),(-7,FH)]
 for sh,sm in ds:
  t=(((a&~sm)<<sh)if sh>0 else((a&~sm)>>-sh))&~o&M
  while t:
   l=t&-t;y=l.bit_length()-1;t^=l;mv.append(((y-sh,y),0))
 for sh,sm in((7,FA),(9,FH),(-9,FA),(-7,FH)):
  t=(((b&~sm)<<sh)if sh>0 else((b&~sm)>>-sh))&~o&M
  while t:
   l=t&-t;y=l.bit_length()-1;t^=l;mv.append(((y-sh,y),0))
 mv.sort(key=lambda m:-(m[0][-1]//8 if s==0 else 7-m[0][-1]//8))
 return mv
def mk(B,s,m):
 p,c=m;a,b,d,e=B if s==0 else(B[2],B[3],B[0],B[1])
 f,t=p[0],p[-1];q=1<<f;w=1<<t
 if b&q:b=b&~q|w
 elif(s==0 and t>=56)or(s and t<8):a&=~q;b|=w
 else:a=a&~q|w
 d&=~c;e&=~c
 return(a,b,d,e)if s==0 else(d,e,a,b)
def ev(B,s):
 a,b,d,e=B
 m=(a.bit_count()-d.bit_count())*100+(b.bit_count()-e.bit_count())*130
 v=m*(120-(a|b|d|e).bit_count())//96
 for r in range(8):v+=(a&RK[r]).bit_count()*AD[r]-(d&RK[r]).bit_count()*AD[7-r]
 v+=((b&CE).bit_count()-(e&CE).bit_count())*6+((a&RK[0]).bit_count()-(d&RK[7]).bit_count())*5
 return v if s==0 else -v
def qs(B,s,al,be,pl):
 N[0]+=1
 if N[0]>NB:raise A
 mv=gn(B,s,1)
 if not mv:return-9999+pl if not(B[2*s]|B[2*s+1])else ev(B,s)
 v=ev(B,s)
 if v>=be:return v
 if v>al:al=v
 for m in mv:
  v=-qs(mk(B,s,m),1-s,-be,-al,pl+1)
  if v>=be:return v
  if v>al:al=v
 return al
def sr(B,s,d,al,be,pl):
 N[0]+=1
 if N[0]>NB:raise A
 k=B+(s,);t=TT.get(k)
 if t and t[0]>=d:
  f,v=t[1],t[2]
  if f==0:return v
  if f==1 and v>=be:return v
  if f==2 and v<=al:return v
 mv=gn(B,s)
 if not mv:return-9999+pl
 if d<=0:return qs(B,s,al,be,pl)
 bv=-10**9;bm=mv[0];fl=2;a0=al
 if t and t[3] in mv:mv=[t[3]]+[x for x in mv if x!=t[3]]
 w=K[pl]
 if w in mv and mv[0]!=w:mv.remove(w);mv.insert(1,w)
 for m in mv:
  v=-sr(mk(B,s,m),1-s,d-1,-be,-al,pl+1)
  if v>bv:bv=v;bm=m
  if v>al:al=v
  if al>=be:
   fl=1
   if not m[1]:K[pl]=m
   break
 if len(TT)>200000:TT.clear()
 if fl==2 and bv>a0:fl=0
 TT[k]=(d,fl,bv,bm)
 return bv
def ch(B,s):
 mv=gn(B,s)
 if len(mv)==1:return "".join(nm(q)for q in mv[0][0])
 N[0]=0;bt=mv[0]
 try:
  for d in range(1,30):
   mv.remove(bt);mv.insert(0,bt)
   bv=-10**9;bb=mv[0];al=-10**9
   for m in mv:
    v=-sr(mk(B,s,m),1-s,d-1,-10**9,-al,1)
    if v>bv:bv=v;bb=m
    if v>al:al=v
   bt=bb
   if N[0]>NB:break
 except A:pass
 return "".join(nm(q)for q in bt[0])
def post(p,y):
 r=u.Request(E+p,data=json.dumps(y).encode(),headers={"content-type":"application/json"})
 try:
  with u.urlopen(r)as z:return json.load(z)
 except Exception as e:sys.exit(f"{p}: {e}")
while True:
 g=post("/game",{})
 if g["status"]=="done":break
 while g["status"]=="your_move":
  B=po(g["position"]);s=0 if g["colour"]=="black" else 1
  m=ch(B,s);print(m,N[0],file=sys.stderr)
  if m not in g["legal_moves"]:m=g["legal_moves"][0]
  g=post("/move",{"game":g["game"],"move":m})
