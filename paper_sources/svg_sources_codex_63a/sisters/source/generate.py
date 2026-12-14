from pathlib import Path
from math import *
from html import escape
import re,json,hashlib
from playwright.sync_api import sync_playwright
import pymupdf
from PIL import Image
root=Path(__file__).resolve().parent
out=root.parent
out.mkdir(exist_ok=True)
import numpy as np, contourpy, scipy.io as sio
work=out
mat=work.parents[2]/"V12_7_Decompiled_Capability_Tuning/outputs/figures/cot_3d_landscape_data.mat"
data=sio.loadmat(mat)
wave=data["e224_mean"].ravel()
dt=data["DT_G"][0]
assert len(wave)==145 and np.array_equal(dt,np.arange(-96,49))
N='#17314B'; S='#425D73'; G='#CAD9E3'; W='#FFFFFF'; T='#007669'; B='#225E9B'; A='#A0580B'; V='#654596'; R='#B43E3C'; J='#187449'
lt='#E0F4EF';lb='#E5F0FC';la='#FFF0D5';lv='#F0EDFB';lr='#FCE9E4';gray='#F2F6F9'
mathfont="'Cambria Math', 'Times New Roman', serif"
def L(e,c):return c if zh else e
def put(s):doc.append(s)
def init(title):
 global doc
 doc=[]
 font=L("'Segoe UI', Arial, sans-serif","'Microsoft YaHei', 'PingFang SC', 'Segoe UI', sans-serif")
 put(f'<svg xmlns="http://www.w3.org/2000/svg" width="1440" height="720" viewBox="0 0 1440 720" xml:lang="{lang}" role="img" aria-labelledby="title" font-family="{font}" stroke-linecap="round" stroke-linejoin="round">')
 put(f'<title id="title">{escape(title)}</title>')
 rect(0,0,1440,720,W)
def group(name):
 if any(s.startswith('<g id') for s in doc):put('</g>')
 put(f'<g id="{name}">')
def rect(x,y,w,h,f='none',c='none',sw=1,r=0,d=''):
 put(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}" fill="{f}" stroke="{c}" stroke-width="{sw}"'+(f' stroke-dasharray="{d}"' if d else '')+'/>')
def path(d,c=S,w=1.6,f='none',dash=''):
 put(f'<path d="{d}" fill="{f}" stroke="{c}" stroke-width="{w}"'+(f' stroke-dasharray="{dash}"' if dash else '')+'/>')
def pts(p,c=S,w=1.6,f='none',closed=False,d=''):
 path('M'+' '.join(f'{x:.3f},{y:.3f}' for x,y in p)+('Z' if closed else ''),c,w,f,d)
def line(x,y,u,v,c=G,w=1.3,d=''):pts([(x,y),(u,v)],c,w,d=d)
def dot(x,y,r=4,f=T,c=W,w=1.2):put(f'<circle cx="{x:.3f}" cy="{y:.3f}" r="{r}" fill="{f}" stroke="{c}" stroke-width="{w}"/>')
def tip(x,y,dx,dy,c,k=8):
 a=atan2(dy,dx);pts([(x,y)]+[(x-k*cos(a+s),y-k*sin(a+s)) for s in [.42,-.42]],'none',0,c,True)
def arr(x,y,u,v,c=S,w=2,k=9,d=''):
 a=atan2(v-y,u-x);line(x,y,u-3*cos(a),v-3*sin(a),c,w,d);tip(u,v,u-x,v-y,c,k)
def bend(d,x,y,dx,dy,c=S,w=2,k=9,dash=''):
 path(d,c,w,dash=dash);tip(x,y,dx,dy,c,k)
def txt(x,y,s,z=16,c=N,b=400,a='start',m=False):
 font=f' font-family="{mathfont}"' if m else ''
 parts=re.split(r'([_^]\{[^}]+\})',s)
 rendered=''
 reset=0
 for i,q in enumerate(parts):
  if i%2:
   dy=round(z*(.245 if q[0]=='_' else -.37),2)
   rendered+=f'<tspan dy="{dy}" font-size="{max(14,round(z*.73,2))}">{escape(q[2:-1])}</tspan>'
   reset=-dy
  elif reset and q:
   rendered+=f'<tspan dy="{reset}">{escape(q)}</tspan>'
   reset=0
  else:rendered+=escape(q)
 put(f'<text x="{x}" y="{y}" font-size="{z}" font-weight="{b}" fill="{c}" text-anchor="{a}"{font}>{rendered}</text>')
def mid(x,y,s,z=16,c=N,b=400):txt(x,y,s,z,c,b,'middle')
def end(x,y,s,z=16,c=N,b=400):txt(x,y,s,z,c,b,'end')
def M(x,y,s,z=21,c=N,a='middle'):txt(x,y,s,z,c,400,a,True)
def heading(x,y,letter,s,c=T):
 txt(x,y,'('+letter+')',21,c,700);txt(x+36,y,s,21,N,700)

def desc(s):put(f'<desc>{escape(s)}</desc>')
def mix(a,b,t):
 return '#'+''.join(f'{round(int(a[i:i+2],16)*(1-t)+int(b[i:i+2],16)*t):02X}' for i in (1,3,5))
def bar(x,y,w,v,c,h=12):
 rect(x,y-h/2,w,h,'#EDF3F8',r=1)
 if v>0:rect(x,y-h/2,w*v,h,c,r=min(1,w*v/2))
def cells(x,y,n,m,w,f,h=15):
 for j in range(m):rect(x+w*j,y-h/2,w-2,h,f if j<n else '#E4ECF4',r=1.2)
def stack(x,y,n,step,w):
 for j in range(n):
  yy=y+j*step
  tail=n==28 and j>=19
  f,c=('#9FC9EA','#396E99')
  if tail:f,c='#8195A9','#435F78'
  elif (n==28 and 10<=j<=17) or (n==40 and j in [0,1,34,38]): f,c='#84D1C2',T
  if j==11:f,c='#FFCA7D',A
  h=step-1.4
  pts([(x,yy),(x+8,yy-4),(x+w+8,yy-4),(x+w,yy)],c,.65,mix(f,W,.38),True)
  pts([(x+w,yy),(x+w+8,yy-4),(x+w+8,yy+h-4),(x+w,yy+h)],c,.75,c,True)
  rect(x,yy,w,h,f,c,.75,0)
  for k in range(1,9):
   a=x+w*k/9
   if tail:line(a-3,yy+h-.6,a+3,yy+.6,'#E1EAF1',1.4)
   else:line(a,yy+.4,a,yy+h-.4,mix(W,f,.4),.8)
def bracket(x,y,u,c):
 path(f'M{x} {y}h9V{u}h-9',c,1.5)
def s1():
 init(L('RMSNorm geometry, image guidance and residual streams','RMSNorm 几何、图像引导与残差流'))
 desc(L('Six angular nodes trace a unit sphere. Tail freezing and the four-stream contrast are experimental choices.','球面弧线上标出六个求积节点。尾层冻结和四流对照均为实验设置。'))
 for x in [474,968]:line(x,19,x,701)
 group('radial-nullspace')
 heading(22,36,'a',L('Shared geometric origin','共同的几何起点'))
 txt(24,74,'RMSNorm',18,N,650)
 cx,cy,r=161,222,122
 for i in range(145):
  a=i/145
  dot(cx-38*a,cy-44*a,r*(1-a),mix('#8ABADD','#FCFEFF',a**.82),'none',0)
 dot(cx,cy,r,'none',B,1.6)
 for k in [-.8,-.55,-.28,0,.28,.55,.8]:
  rad=r*sqrt(1-k*k)
  pts([(cx+rad*cos(t),cy+k*r*.983+rad*.182*sin(t)) for t in np.linspace(0,2*pi,128)],'#87B6D5',.8)
 for k in [.28,.59,.86]:
  put(f'<ellipse cx="{cx}" cy="{cy}" rx="{r*k}" ry="{r}" fill="none" stroke="#78AACE" stroke-width="0.9"/>')
 th=-pi*.29
 x,y=cx+r*cos(th),cy+r*sin(th)
 def plane(a,b):return x+49*a+20*b,y+38*a-11*b
 pts([plane(i,j) for i,j in [(-1,-1),(-1,1),(1,1),(1,-1)]],T,1.1,'#CEF0E9',True)
 for k in np.linspace(-1,1,9)[1:-1]:pts([plane(k,-1),plane(k,1)],'#78C6B9',.9)
 for k in [-.5,0,.5]:pts([plane(-1,k),plane(1,k)],'#78C6B9',.9)
 dot(cx,cy,3.5,N,'none');arr(cx,cy,x,y,N,2.1)
 arr(x,y,x+48,y-62,R,2.3,10)
 M(173,159,'x',20);M(49,113,'S^{d−1}',21,B)
 txt(301,80,L('Radial nullspace','径向零空间'),16,R,700)
 M(327,115,'ε = 0',19,R,'start')
 group('equiangular-quadrature')
 def arc(t):return cx+r*cos(t),cy+r*sin(t)
 pts([arc(t) for t in np.linspace(th,.72,90)],T,3.6)
 for k in np.polynomial.legendre.leggauss(6)[0]:dot(*arc(th+(k+1)*(.72-th)/2),5.9,T,W,1.8)
 path('M281 204L304 185H323',T,1.3)
 txt(317,171,'EquiAng-GL6',18,T,700)
 txt(308,213,L('6 nodes','6 个求积节点'),16,S,600)
 txt(306,263,L('Speed decay','角速度衰减'),16,S,600)
 M(329,310,'O',22,R);M(369,298,'1',18,R);line(357,303,381,303,R,1.4);M(369,320,'ρ',19,R)
 path('M351 281Q338 302 351 324M387 281Q400 302 387 324',R,1.8)
 line(24,368,451,368)
 mid(116,399,L('Peak first-order error','一阶近似误差峰值'),16,S,600);mid(116,430,'152.78×',22,R,700)
 arr(208,411,253,411,S,1.7)
 mid(357,399,L('Quadrature error','求积误差'),16,S,600);mid(357,430,'< 0.5%',22,T,700)
 mid(238,465,L('EquiAng-GL6 wins 216/216 controlled trials','EquiAng-GL6 在 216/216 次受控比较中胜出'),17,T,650)
 line(24,485,451,485)
 group('swiglu-signs')
 txt(24,517,L('SwiGLU cancellation by quadrant','SwiGLU 四象限抵消'),19,N,700)
 cx,cy=113,617
 for i in [-1,1]:
  for j in [-1,1]:
   col=T if i*j>0 else R
   rect(cx+min(0,76*i),cy+min(0,-76*j),76,76,lt if i*j>0 else lr)
   for a in [380,740,1240,1840,2600]:
    pts([(cx+i*t,cy-j*a/t) for t in np.linspace(a/70,70,32)],mix(col,W,.58),.85)
   arr(cx,cy,cx+42*i,cy-j*42,col,1.8,7)
   mid(cx+55*i,cy-53*j+5,('+' if i>0 else '−')+('+' if j>0 else '−'),15,col,700)
 arr(29,cy,204,cy,N,1.25,7);arr(cx,698,cx,530,N,1.25,7)
 M(213,623,'u',17);M(132,550,'v',17)
 arr(248,554,432,554,T,5,12);arr(432,576,264,576,'#D96D52',5,12)
 M(343,624,'C_{sign} = 12.67×',22,R);M(343,670,'C_{total} = 23.37×',22,T)
 group('dit-blocks')
 heading(495,36,'b',L('Vision DiT guidance and training','视觉 DiT 的引导与训练'))
 txt(497,75,'FLUX Krea 2',19,N,700);end(947,75,L('28 blocks','28 个模块'),17,S,600)
 stack(529,103,28,10.6,98)
 end(522,111,'B0',14,S);end(522,397,'B27',14,S)
 bracket(647,104,202,B);txt(680,149,L('Early blocks','前段模块'),17,B,650);txt(680,176,'B0–B9',16,S)
 bracket(647,208,291,T);txt(680,225,'B10–B17',18,T,700)
 txt(680,252,L('Singularity band','奇点密集区'),16,S,600)
 line(636,222,642,222,A,2);path('M642 222V276H671',A,1.45)
 txt(680,282,L('B11 peak  1.796','B11 峰值  1.796'),18,A,700)
 bracket(647,304,397,'#45627C');txt(680,339,'B19–B27',18,B,700)
 txt(680,369,L('Frozen tail mask','尾段冻结掩码'),17,S,600)
 line(495,417,947,417)
 group('spatial-guidance')
 txt(495,450,L('Inference guidance','推理引导'),19,N,700);end(947,450,L('Spatial CFGNorm','空间 CFGNorm'),17,T,650)
 txt(496,480,L('Oversaturated pixels','过饱和像素占比'),16,S,600)
 end(947,480,L('One image · 0–40% scale','单张图像 · 量程 0–40%'),15,S)
 for j,(s,v) in enumerate([(L('Raw CFG','原始 CFG'),.3796),('CFGNorm',.0022)]):
  y=505+29*j;txt(496,y+5,s,16,S,600);bar(600,y,263,v/.40,'#DC785D' if not j else T,12);end(947,y+6,f'{v*100:g}%',17,R if not j else T,700)
 line(495,560,947,560)
 group('v9-cold-start')
 txt(495,593,L('Few-step training','少步训练'),19,N,700)
 end(947,593,L('V9 cold start','V9 冷启动'),17,B,650)
 mid(721,627,L('Blind ratings tied at 120 and 300 steps','120 步与 300 步的盲评分数持平'),17,S,600)
 for j,(s,v) in enumerate([(L('Steps','训练步数'),'−60%'),(L('Time','训练耗时'),'−59.9%')]):
  x=602+j*234;mid(x,657,s,15,S,600);mid(x,690,v,22,T,700)
 line(720,646,720,695)
 group('guard-105-sites')
 heading(988,36,'c',L('Frontier LLM structural contrasts','前沿语言模型的结构对照'))
 txt(990,75,'Qwen4-35B',19,N,700);end(1416,75,L('40 layers','40 层'),17,S,600)
 stack(998,104,40,7.35,72)
 for j,s,yy,col in [(0,'L0, L1',113,T),(11,'L11  hc_norm',189,A),(34,'L34',352,T),(38,'L38',389,T)]:
  y=104+j*7.35+1;path(f'M1079 {y}H1090L1100 {yy-5}H1110',col,1.35);txt(1120,yy,s,16,col,700)
 txt(1212,113,'Guard-105',19,T,700)
 txt(1212,141,L('Norms and routers','归一化层与路由器'),15,S,600)
 txt(1120,228,L('Correct answers','答对题数'),17,N,650);end(1416,228,L('Gain of 25','增加 25 题'),16,T,650)
 for j,(s,n) in enumerate([(L('L11 only','仅保护 L11'),225),('Guard-105',250)]):
  y=260+j*46;txt(1120,y+5,s,15,S,600);bar(1212,y,123,n/558,T if j else '#88A9C4');end(1416,y+6,str(n)+'/558',16,T if j else S,700)
 line(989,417,1416,417)
 group('mhc-residual-contrast')
 txt(990,450,'320B mHC-4',19,N,700);end(1416,450,L('Reviewed refusals','人工复核拒答数'),16,S,600)
 for k in [0,1]:
  x=995+k*232
  mid(x+94,487,L('One stream','单流写入') if k==0 else L('Four streams','四流写入'),17,T if k else B,650)
  for j in range(4):
   y=508+j*20;col=(B if k==0 else T) if j==0 or k else '#B8CADB'
   for i in range(5):rect(x+i*8,y-5,6,10,col,r=.9)
   path(f'M{x+44} {y}H{x+74}C{x+111} {y} {x+113} 538 {x+144} 538',col,2.8)
  dot(x+144,538,4,N,W,1);arr(x+148,538,x+188,538,T if k else B,2.6)
  cells(x,600,15 if k else 1,16,12,T if k else B,15)
  mid(x+94,641,'15/16' if k else '1/16',22,T if k else B,700)
 arr(1186,633,1225,633,S,1.6)
 M(1204,688,'p = 1.2 × 10^{−4}',21,N)


def wx(t):return 669+(t+96)*3.1
def wy(y):return 277-326*y
def surface():
 # Oblique projection of a smooth illustrative potential with two minima.
 def h(x,y):
  return (.13*x**2+.17*y**2+.16*x*y
          -.88*np.exp(-((x+.99)**2/.38+(y+.04)**2/.62))
          -.99*np.exp(-((x-.96)**2/.42+(y-.03)**2/.65))
          +.1*np.sin(2.5*x+y))
 def proj(x,y,z=None):
  if z is None:z=h(x,y)
  return 298+117*x+43*y,219+7*x-82*y-52*z
 u=np.linspace(-1.78,1.78,121);v=np.linspace(-1.12,1.12,91)
 X,Y=np.meshgrid(u,v);Z=h(X,Y)
 # Low-contrast facets encode height, fine solid lines the two coordinate directions.
 xx=np.linspace(u.min(),u.max(),45);yy=np.linspace(v.min(),v.max(),21)
 for q,r in reversed(list(zip(yy,yy[1:]))):
  for p,t in zip(xx,xx[1:]):
   z=h((p+t)/2,(q+r)/2)
   col=mix('#F9FCFF','#A7CFE9' if p<0 else '#97D7C9',max(0,min(1,(.8-z)*.59)))
   pts([proj(p,q),proj(t,q),proj(t,r),proj(p,r)],col,.8,col,True)
 for x in xx[::2]:pts([proj(x,t) for t in v],'#A4BECF',.72)
 for y in yy:pts([proj(t,y) for t in u],'#A4BECF',.72)
 cg=contourpy.contour_generator(x=u,y=v,z=Z)
 for z in np.arange(-.84,.8,.126):
  for segment in cg.lines(z):
   pts([proj(x,y,z) for x,y in segment],('#498CB3' if np.mean(segment[:,0])<0 else '#419B92') if z<-.1 else '#799BB2',1.07)
 for p in [[proj(t,-1.12) for t in u],[proj(t,1.12) for t in u],[proj(-1.78,t) for t in v],[proj(1.78,t) for t in v]]:pts(p,'#7192AD',1.2)
 def trajectory(p,c,indices):
  pts(p,W,4.8);pts(p,c,2.65)
  for i in indices:tip(*p[i],p[i][0]-p[i-3][0],p[i][1]-p[i-3][1],c,10)
  dot(*p[0],3.6,W,c,1.8)
 p=[proj(-1+.375*cos(t),.06+.51*sin(t)) for t in np.linspace(0,2*pi,100)]
 trajectory(p,B,[28,79])
 p=[proj(-.18+.25*sin(4*t+.5)+.13*sin(10*t),.43+.265*cos(3*t)+.116*sin(8*t)) for t in np.linspace(0,4.84,200)]
 trajectory(p,A,[50,131,199])
 p=[proj(x,y) for x,y in zip(np.linspace(.22,1.02,76),np.linspace(.68,.05,76)+.13*np.sin(np.linspace(0,2*pi,76)))]
 trajectory(p,T,[27,68]);dot(*p[-1],5,T,W,1.5)
def s3():
 init(L('State occupancy, closure timing and budget control','状态占据、闭合时序与预算控制'))
 desc(L('Schematic saddle and control profile. The L25 curve shows all 145 measured mean routing weights aligned to closure.','鞍点与控制势垒为示意图。L25 曲线按闭合事件对齐，保留全部 145 个路由权重均值。'))
 group('occupancy-schematic')
 heading(22,36,'a',L('Three dynamical regimes','三种动力学状态'))
 end(570,35,L('2,048-D sphere','2,048 维球面'),16,S,600)
 txt(24,72,L('Schematic saddle hypothesis','鞍点示意假说'),17,A,650)
 end(455,72,L('Permutation test','置换检验'),15,S,600);M(569,72,'p = 0.268',18,S,'end')
 surface()
 for x,idx,s,num,col in [(25,'I',L('Limit-cycle loop','极限环循环'),'17.75',B),(197,'II',L('Diffuse rumination stall','弥散反刍停滞'),'22.02',A),(401,'III',L('Closed answer basin','闭合答案盆地'),'20.92',T)]:
  line(x,339,x+(182 if idx=='II' else 158),339,col,2.2)
  txt(x,368,idx+'   '+s,17 if zh else 15,col,700)
  txt(x,402,L('Eff. rank','有效秩'),16,S,600);end(x+(182 if idx=='II' else 158),403,num,20,N,650)
 line(594,20,594,415)
 group('closure-wave')
 heading(616,36,'b',L('Bottom-up closure phase wave','自底向上的闭合相位波'))
 end(1416,35,L('Aligned to the closing token','按闭合词元对齐'),16,S,600)
 txt(619,76,L('L25:E#224 mean routing weight','L25:E#224 平均路由权重'),17,N,650)
 for v in [0,.25,.5]:
  y=wy(v);line(669,y,wx(48),y,G,1);end(657,y+5,str(v),15,S)
 line(669,97,669,277,S,1.2);line(669,277,wx(48),277,S,1.2)
 for t in [-96,-72,-48,-24,0,24,48]:
  x=wx(t);line(x,278,x,283,S,1);mid(x,302,str(t).replace('-','−'),14,S)
 line(wx(0),96,wx(0),277,'#D5915E',1.4)
 pts([(wx(-96),277)]+list(zip(wx(dt),wy(wave)))+[(wx(48),277)],'none',0,'#D9F1ED',True)
 group('e224-mean')
 path('M'+' '.join(f'{x:.9f},{y:.12f}' for x,y in zip(wx(dt),wy(wave))),T,2.6)
 group('peak-to-late-mean')
 xp,yp=wx(-1),wy(wave.max())
 dot(xp,yp,4.5,R,W,1.2)
 path(f'M{xp-5} {yp}H907L893 120',R,1.2)
 txt(688,139,L('Peak to late mean','峰值与后段均值之比'),15,S,600)
 txt(688,169,L('773.79× drop','下降 773.79 倍'),20,T,700)
 mid(895,332,L('Token offset from closure','距闭合事件的词元偏移'),15,S,600)
 line(1139,62,1139,329)
 txt(1161,80,L('Raw L39 turnover','L39 原始更替率'),17,N,650)
 M(1161,111,'Δt = 0',18,S,'start');end(1416,111,'96.15%',21,T,700)
 M(1161,142,'p = 0.005',18,N,'start')
 line(1161,159,1416,159)
 txt(1161,186,L('5-fold out-of-sample AUROC','五折样本外 AUROC'),16,N,650)
 txt(1161,220,L('Pre vs. post','闭合前后区分'),16,S,600);end(1416,220,'0.994',20,T,700)
 txt(1161,260,L('Pre-close lead','闭合前先行信号'),16,S,600);end(1416,260,'0.834',20,B,700)
 M(1161,296,'−e_{2}',21,B,'start');end(1416,296,L('Event-aligned','事件对齐'),15,S,600)
 group('depth-relay')
 for j,(x,s) in enumerate([(710,'L25:E#224'),(913,'L31:E#252'),(1117,'L35:E#236'),(1320,'L39:E#172')]):
  col=T if j==0 else B if j<3 else V
  y=395-j*10
  if j<3:arr(x+67,y-3,x+137,y-10,S,1.65,9)
  mid(x,y+5,s,18,col,700)
 mid(710,426,L('Closure highway','闭合通路'),15,T,600)
 mid(1320,399,L('Exit','出口'),16,V,600)
 line(22,444,1418,444)
 group('budget-push')
 heading(22,479,'c',L('Proportional budget clock and barrier crossing','比例预算时钟与跨势垒控制'))
 end(1416,478,L('Token budget B = 5,120','词元预算 B = 5,120'),16,S,600)
 # Left panel represents the potential, distinct from the token clock below.
 txt(25,517,L('Potential','势能'),15,S,600)
 path('M42 542 C70 592 104 625 147 625 C233 625 300 520 378 520 C456 520 485 631 568 631 C610 631 634 582 659 550 L659 646 H42Z','none',0,'#F1F6FA')
 path('M42 542 C70 592 104 625 147 625 C233 625 300 520 378 520 C456 520 485 631 568 631 C610 631 634 582 659 550',S,2.1)
 path('M147 625 C233 625 300 520 378 520',A,3.2)
 tip(376,520,1,-.08,A,11)
 path('M378 520 C456 520 485 631 568 631',T,3.2)
 tip(563,632,1,.06,T,11)
 dot(147,625,6.5,B,W,1.6);dot(568,631,6.5,T,W,1.6)
 mid(153,579,L('Rumination','反刍'),16,B,650);mid(563,558,L('Answer basin','答案盆地'),16,T,700)
 mid(563,589,L('After </think>','出现 </think> 后'),15,S,600)
 txt(29,688,L('Push window','推力时窗'),16,A,650)
 M(254,690,'0.56 𝐵 → 0.76 𝐵',20,A)
 rect(35,654,335,6,'#DDE7EE',r=1)
 rect(35+.56*335,654,.2*335,6,'#CB7829')
 for f in [.56,.76]:line(35+335*f,651,35+335*f,663,A,1.4)
 end(659,685,L('OP_NOOP · zero drift','OP_NOOP · 零漂移'),16,T,650)
 line(691,499,691,700)
 group('matched-accuracy')
 txt(716,519,L('Answer accuracy','答案正确率'),18,N,700)
 end(1130,519,L('Baseline → control','基线 → 干预'),15,S,600)
 for j,(label,a,b) in enumerate([('Hard100',.21,.57),('ZC60',44/60,59/60)]):
  y=562+65*j
  txt(716,y+5,label,16,N,650)
  bar(803,y-8,174,a,'#88A9C4',11);bar(803,y+8,174,b,T,11)
  end(1130,y+5,['21% → 57%','73.3% → 98.3%'][j],17,T,700)
 txt(716,686,L('Hard100 paired gains and losses','Hard100 配对得分与失分'),16,S,600);end(1130,686,'36:0',18,N,700)
 line(1151,499,1151,700)
 group('control-limits')
 txt(1173,519,L('Exp. 1','实验一'),17,N,700)
 txt(1173,554,L('Pre-gate zero drift','门前零漂移'),16,S,600);end(1416,554,'16/16',18,T,700)
 line(1173,579,1416,579)
 txt(1173,611,'Frontier L8',17,N,700)
 txt(1173,650,L('Closed','已闭合'),16,S,600);end(1416,650,'31/40',18,B,700)
 txt(1173,686,L('Correct','答对'),16,S,600);end(1416,686,'0/40',18,R,700)


def s4():
 init(L('Static weight forging and dynamic indexed emission','静态权重原位改写与动态索引发射'))
 desc(L('A BF16 update reuses existing parameter slots. The runtime selects a token sequence at L25 and emits successive IDs at L39.','BF16 更新复用已有参数槽。运行时在 L25 捕获键，查表后由 L39 按游标依次写出词元编号。'))
 group('static-parameter-topology')
 heading(22,36,'a',L('In-place BF16 weight forging','BF16 权重原位改写'))
 end(1416,36,L('Static parameter topology','静态参数拓扑'),18,B,650)
 line(23,54,1417,54)
 mid(106,90,L('Signed update','带符号更新'),18,N,700)
 mid(335,90,L('BF16 rounding','BF16 舍入'),18,N,700)
 mid(631,90,L('In-place write · L25:E#255','原位写入 · L25:E#255'),18,N,700)
 group('signed-delta')
 values=[[1,0,-1,1,0,-1],[-1,-1,1,0,1,0],[0,1,1,-1,0,1],[1,0,-1,0,-1,-1]]
 for j,row in enumerate(values):
  for i,v in enumerate(row):
   x=37+i*23;y=112+j*23
   rect(x,y,21.6,21.6,[gray,lt,lr][v],r=1)
   if v:mid(x+10.8,y+16,'+' if v>0 else '−',17,T if v>0 else R,650)
 path('M34 110H28V205H34M178 110H184V205H178',N,1.4)
 M(106,240,'ΔW',22,B)
 arr(198,158,244,158,B,1.8)
 group('bf16-rounding')
 arr(261,209,410,209,S,1.25,7);arr(261,209,261,105,S,1.25,7)
 line(267,203,401,114,'#ACC4D7',1.7)
 for j in range(5):
  x=267+27*j;y=194-18*j
  line(x,y,x+27,y,T,2.6)
  if j<4:line(x+27,y,x+27,y-18,T,1.6)
  dot(x+13.5,y,3.7,T,W,1.2)
 mid(335,240,L('Round to nearest','舍入到最近值'),16,S,600)
 arr(423,158,480,158,B,1.8)
 group('native-down-matrix')
 for j in range(8):
  for i in range(19):
   x=502+i*14;y=105+j*14
   edit=(6<=i<12 and 2<=j<6)
   f=(['#F9CF92','#E79948','#F1B267'] if edit else ['#D9EAF7','#B6D8F0','#98C5E5','#C9E3F6'])[(j*13+i*3+(i*j)%7)%(3 if edit else 4)]
   rect(x,y,12.8,12.8,f)
 rect(584.6,131.6,85.5,57.5,'none',A,1.9,1)
 path('M497 103H491V218H497M772 103H778V218H772',N,1.3)
 M(521,242,'W_{down}',20,N)
 rect(573,229,12,12,'#98C5E5');txt(591,241,L('Frozen','冻结区'),15,B,600)
 rect(675,229,12,12,'#F1B267');txt(693,241,L('Updated','改写区'),15,A,600)
 line(24,260,790,260)
 group('allocation-and-drift')
 for x,a,b,c in [(147,L('Element count unchanged','元素总数不变'),'805,830,656',N),(381,L('Added parameter slots','新增参数槽'),'+0',B),(568,L('Target in Top-8','目标进入前 8'),'0% → 100%',T),(724,L('Protected drift','保护集漂移'),'0.000000',T)]:
  mid(x,291,a,15,S,600);mid(x,327,b,21,c,700)
 line(813,74,813,337)
 group('empirical-scope')
 txt(837,90,L('A1 · Known fact','A1 · 已知事实'),18,N,700)
 end(1415,90,L('Successful trials','成功次数'),15,S,600)
 for j,(label,k,n) in enumerate([(L('Canonical','标准问法'),4,4),(L('Tool','工具调用'),4,4),(L('Paraphrase','改写问法'),9,12),('STEM',8,8)]):
  y=124+j*29;txt(838,y+5,label,16,S,600)
  cells(1002,y,k,n,24,T,15)
  end(1414,y+6,f'{k}/{n}',17,T,700)
 line(838,234,1415,234)
 txt(838,263,L('Track B5 · Unseen code','B5 组 · 未见代码'),18,N,700)
 for i,label in enumerate([L('Multihop','多跳'),L('Canonical','标准问法'),L('Paraphrase','改写问法'),L('Tool','工具调用')]):
  x=838+i*149
  txt(x,294,label,15,S,600)
  cells(x,319,0 if i else 4,4,19,B,15)
  end(x+125,325,'0/4' if i else '4/4',17,R if i else B,650)
 line(23,355,1417,355,'#B8CDDB',1.5)
 group('indexed-emission')
 heading(22,392,'b',L('SEQ_MEM_EMIT · Indexed sequence emission','SEQ_MEM_EMIT · 索引序列发射'))
 end(1416,392,L('Dynamic runtime state','动态运行时状态'),18,T,650)
 group('key-and-address')
 mid(97,440,L('Key capture','捕获键'),17,N,700)
 mid(294,440,L('Runtime address','运行时槽地址'),17,N,700)
 for i in range(8):
  for j in range(4):
   rect(37+i*15,469+j*15,13.5,13.5,['#BAD9F2','#729FCA','#DDEDF9','#98C4E8'][(i*j+j+2*i)%4])
 for j in range(4):
  y=476+j*15
  path(f'M160 {y} C183 {y} 182 499 201 499',B,1.45)
 arr(199,499,230,499,B,1.9)
 for j in range(5):
  y=460+j*16
  rect(243,y,103,13.5,lt if j==2 else gray,T if j==2 else '#A8BDCF',1,1)
  for i in range(1,8):line(243+12.9*i,y+1,243+12.9*i,y+12,T if j==2 else '#BDD0DD',.75)
 mid(98,570,'L25',18,B,700);M(294,570,'a',22,T)
 arr(350,499,396,499,T,2)
 group('bounded-sequence-table')
 txt(411,440,L('Bounded sequence lookup','有界序列查表'),17,N,700)
 M(907,440,'s_{a} = (w_{1}, …, w_{m})',20,T,'end')
 vals=['42','57','12','23','23','17','248046']
 for j in range(2):
  y=498+j*39
  txt(410,y+6,[L('Target','目标'),L('Foil','改派对照')][j],16,T if j==0 else B,650)
  for i,n in enumerate(vals):
   x=492+i*56;w=54 if i<6 else 81
   if j==0:mid(x+w/2,470,str(i+1),14,S,600)
   rect(x,y-16,w,32,(la if j else lt) if i==3 else (gray if not j else '#ECF4FB'),r=1.5)
   mid(x+w/2,y+6,'16' if j and i==3 else n,17,(A if j else T) if i==3 else N,700 if i==3 else 550)
 rect(658.5,480.5,57,74,'none',A,1.6,2)
 txt(410,590,L('Token cursor','词元游标'),16,S,600)
 M(594,590,'i → i + 1',20,T)
 path('M687 558V582H743V564',T,1.8);tip(743,559,0,-1,T,8)
 end(906,590,L('Write at L39','在 L39 写出'),16,T,700)
 group('prefix-outcomes')
 line(940,418,940,601)
 txt(963,440,L('Exact sequences','序列完全匹配'),17,N,700)
 end(1416,440,L('16 prompts','16 条提示'),15,S,600)
 for j,(s,n,c) in enumerate([(L('Indexed target','索引目标'),16,T),(L('Reassigned foil','改派对照'),16,B),(L('Scalar injection','静态标量注入'),0,R)]):
  y=476+j*36;txt(963,y+5,s,16,S,600);cells(1120,y,n,16,14,c,17);end(1416,y+6,str(n)+'/16',17,c,700)
 txt(963,590,L('Scalar prefix collapse','标量注入前缀坍缩'),16,R,600);end(1416,590,'40 → 1459',18,R,700)
 group('paired-test-and-dormancy')
 line(23,620,1416,620)
 txt(25,652,L('Dormant bystanders across seven arms','七组实验中的旁观样本'),17,N,700)
 txt(25,689,L('Bitwise identical tokens and lengths','词元编号与长度逐比特一致'),16,S,600)
 cells(403,664,16,16,20,B,22)
 end(810,671,'16/16',20,B,700)
 line(940,637,940,697)
 txt(962,652,L('Indexed target vs. static scalar','索引目标与静态标量配对比较'),17,N,700)
 txt(962,690,L('Paired wins and losses','配对胜负'),16,S,600)
 mid(1174,690,'16:0',19,T,700)
 M(1416,690,'p = 3.05 × 10^{−5}',20,N,'end')


check="""() => {
 const box=e=>{const r=e.getBoundingClientRect();return [r.left,r.top,r.right,r.bottom]};
 const els=s=>Array.from(document.querySelectorAll(s));
 const labels=els('text').map(e=>[e.textContent,box(e)]);
 let overlaps=[],outside=[];
 for(let [i,[s,[a,b,c,d]]] of labels.entries()){
  for(let [t,[x,y,u,v]] of labels.slice(i+1))
    if(Math.min(c,u)>Math.max(a,x)&&Math.min(d,v)>Math.max(b,y)) overlaps.push([s,t,Math.min(c,u)-Math.max(a,x),Math.min(d,v)-Math.max(b,y)]);
 }
 for(let e of els('text,tspan,path,circle,ellipse,rect')){
  let [a,b,c,d]=box(e), r=e.getAttribute('stroke')&&e.getAttribute('stroke')!='none'?parseFloat(e.getAttribute('stroke-width')||1)/2:0;
  if(a<r-.001||b<r-.001||c>1440-r+.001||d>720-r+.001) outside.push([e.outerHTML.slice(0,90),a,b,c,d]);
 }
 return {texts:labels.length,spans:els('tspan').length,overlaps,outside}
}"""
bad=r'[\x21\uFF01]|旗舰|Flagship|准主论文|压测|铸刻|反超|清零|洗壳|脑补|认怂|ModelSandbox|MATLAB|Act\s*[1-6]|第.{1,3}幕|双关|wordplay|\bmental\b|\bmetal\b|<image|foreignObject|data:image|<filter|<script'
def render(fn,base):
 global zh,lang
 for lang in ['en','zh']:
  zh=lang=='zh'
  fn()
  name=base+'_'+lang
  svg='\n'.join(doc+['</g>','</svg>'])
  assert not re.search(bad,svg,re.I)
  assert not re.search(r'\bSVG\b|[＊*^]|1/[pρ]|0\.(56|76)B|W_down|S\^\{',re.sub('<[^>]*>','',svg),re.I)
  assert not re.search(r'<(?:image|filter|foreignObject|script)\b|stroke-dasharray|data:image',svg,re.I)
  file=out/(name+'.svg');file.write_text(svg,encoding='utf8')
  page.goto(file.as_uri());page.evaluate('document.fonts.ready')
  r=page.evaluate(check)
  visible=page.locator("svg").text_content()
  assert not re.search(bad+r'|\bSVG\b|1/[pρ]|0\.(56|76)B|W_down|S\^\{',visible,re.I)
  assert page.evaluate('''() => Array.from(document.querySelectorAll("text,tspan")).every(e=>{
    const z=parseFloat(getComputedStyle(e).fontSize);return z>=14 && z<=22})''')
  page.screenshot(path=str(file.with_suffix('.png')))
  im=Image.open(file.with_suffix('.png'))
  assert im.size==(2880,1440)

  page.goto('about:blank')
  page.set_content('<html><head><style>@page{size:1440px 720px;margin:0}html,body,svg{margin:0;display:block;print-color-adjust:exact;-webkit-print-color-adjust:exact}</style></head><body>'+svg+'</body></html>')
  page.evaluate('document.fonts.ready')
  assert page.evaluate(check)==r
  if fn.__name__=="s3":
   points=np.array([list(map(float,p.split(","))) for p in re.findall(r"([0-9.]+,[0-9.]+)",page.locator("#e224-mean path").first.get_attribute("d"))])
   assert points.shape==(145,2) and np.allclose(points[:,0],wx(dt),atol=1e-10,rtol=0) and np.allclose(points[:,1],wy(wave),atol=1e-10,rtol=0)
   r["curve_points"]=len(points)
   r["max_absolute_weight_error"]=float(np.max(abs((277-points[:,1])/326-wave)))
   r["peak_offset"]=int(dt[wave.argmax()]);r["peak"]=float(wave.max())
  pdf=file.with_suffix('.pdf')
  page.pdf(path=str(pdf),prefer_css_page_size=True,print_background=True)
  with pymupdf.open(pdf) as original:
   assert len(original)==1 and 540<=original[0].rect.height<541
   assert list(original[0].rect)==[0,0,1080,540]
   data=original.tobytes(garbage=4,deflate=True)
  pdf.write_bytes(data)
  with pymupdf.open(pdf) as d:
   p=d[0]
   r.update(pages=len(d),images=len(p.get_image_info()),image_objects=sum('/Subtype /Image' in d.xref_object(i) for i in range(1,d.xref_length())),points=list(p.rect)[2:],png=list(im.size),fonts=sorted(set(t[3].split('+')[-1] for t in p.get_fonts())),vector_paths=len(p.get_drawings()))
   assert len(d)==1 and r['images']==r['image_objects']==0 and r['points']==[1080,540] and len(p.get_text())>100
   assert all(len(d.extract_font(font[0])[-1]) for font in p.get_fonts())
   r['embedded_fonts']=True
   assert '\ufffd' not in p.get_text()
   assert not re.search(bad+r'|\bSVG\b',p.get_text(),re.I)
   r['forbidden_terms']=0
   r['text_pairs']=r['texts']*(r['texts']-1)//2
  r['sha256']={ext:hashlib.sha256(file.with_suffix('.'+ext).read_bytes()).hexdigest() for ext in ('svg','png','pdf')}
  print(name, r['texts'],r['overlaps'],r['outside'],r['pages'],r['images'],r['vector_paths'],flush=True)
  report[name]=r
with sync_playwright() as pw:
 browser=pw.chromium.launch(executable_path=r'C:\Program Files\Google\Chrome\Application\chrome.exe',headless=True)
 page=browser.new_page(viewport={'width':1440,'height':720},device_scale_factor=2)
 report={}
 for f,b in [(s1,'fig1_s1_rmsnorm_dit'),(s3,'fig1_s3_cot_physics'),(s4,'fig6_s4_forging_seq')]:
  render(f,b)
 (root/'checks.json').write_text(json.dumps(dict(chrome=browser.version,mat_sha256=hashlib.sha256(mat.read_bytes()).hexdigest(),checks=report),indent=2,ensure_ascii=False),encoding='utf8')
 assert not any(r['overlaps'] or r['outside'] for r in report.values())
 browser.close()


