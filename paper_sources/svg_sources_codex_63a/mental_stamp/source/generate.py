from pathlib import Path
from math import *
from html import escape
import re,sys,json,hashlib
from playwright.sync_api import sync_playwright
import pymupdf
from PIL import Image
root=Path(__file__).resolve().parent
out=root.parent if root.name=='source' else root/'out'
out.mkdir(exist_ok=True)
N='#17314B'; S='#425D73'; G='#CAD9E3'; W='#FFFFFF'; T='#007669'; B='#225E9B'; A='#A0580B'; V='#654596'; R='#B43E3C'; J='#187449'
lt='#E0F4EF';lb='#E5F0FC';la='#FFF0D5';lv='#F0EDFB';lr='#FCE9E4';gray='#F2F6F9'
mathfont="'Cambria Math', 'STIX Two Math', 'Times New Roman', serif"
def L(e,c):return c if zh else e
def put(s):doc.append(s)
def init(title):
 global doc
 doc=[]
 font=L("'Segoe UI', 'Helvetica Neue', Arial, sans-serif","'Microsoft YaHei', 'PingFang SC', 'Segoe UI', sans-serif")
 put(f'<svg xmlns="http://www.w3.org/2000/svg" width="1440" height="740" viewBox="0 0 1440 740" xml:lang="{lang}" role="img" aria-labelledby="title" font-family="{font}" stroke-linecap="round" stroke-linejoin="round">')
 put(f'<title id="title">{escape(title)}</title>')
 rect(0,0,1440,740,W)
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
 for i,q in enumerate(parts):
  if i%2:
   dy=round(z*(.245 if q[0]=='_' else -.37),2)
   rendered+=f'<tspan dy="{dy}" font-size="{round(z*.73,2)}">{escape(q[2:-1])}</tspan><tspan dy="{-dy}">&#8202;</tspan>'
  else:rendered+=escape(q)
 put(f'<text x="{x}" y="{y}" font-size="{z}" font-weight="{b}" fill="{c}" text-anchor="{a}"{font}>{rendered}</text>')
def mid(x,y,s,z=16,c=N,b=400):txt(x,y,s,z,c,b,'middle')
def end(x,y,s,z=16,c=N,b=400):txt(x,y,s,z,c,b,'end')
def M(x,y,s,z=21,c=N,a='middle'):txt(x,y,s,z,c,400,a,True)
def heading(x,y,letter,s,c=T):
 txt(x,y,'('+letter+')',21,c,700);txt(x+36,y,s,21,N,700)
def node(x,y,w,h,t,c=T,f=lt,z=16,m=False):
 rect(x-w/2,y-h/2,w,h,f,c,1.4,7)
 if m:M(x,y+6,t,z,c)
 else:mid(x,y+5,t,z,c,600)
def cells(x,y,n,total=16,w=16,h=13,c=B):
 for i in range(total):rect(x+i*w,y,w-3,h,c if i<n else W,c if i<n else '#A4B8CB',1,2)
def matrix(x,y,w,h,n,m,colors,fn=lambda i,j:(i*37+j*19+i*j)%5):
 for i in range(n):
  for j in range(m):
   rect(round(x+j*w/m,2),round(y+i*h/n,2),round(w/m-.9,2),round(h/n-.9,2),colors[fn(i,j)%len(colors)])
 for a,u in [(x-3,4),(x+w+2,-4)]:path(f'M{a+u} {y-4}H{a}V{y+h+3}H{a+u}',S,1.4)
cool=['#E4EFF9','#CADFF2','#A3C7E6','#D6E9F6','#B9D3EB']
def vocab(x,y,w,h):
 rows=[1,3,6,10,12,15,20,22,26,29]
 matrix(x,y,w,h,32,8,cool+[R,'#DD7061'],lambda i,j:5+j%2 if i in rows else (i*13+j*7+i*j)%5)
def plane(x,y,w,h,c='#78B9B1',f=lt):
 def xy(i,j):return x+w*(.74*i-.26*j),y+h*(.35*i+.65*j)
 pts([xy(i,j) for i,j in [(-1,-1),(1,-1),(1,1),(-1,1)]],c,1.4,f,True)
 for i in range(-4,5):
  for p,q in [(xy(i/5,-1),xy(i/5,1)),(xy(-1,i/5),xy(1,i/5))]:line(*p,*q,c,.7)
def stack(x,y,w,n=40,dy=5,dx=26):
 for i in range(n):
  a=y-i*dy
  edge,face,side=('#7198BE','#D7E9F8','#90B5D9')
  if n==17 or 15<=i<=31:edge,face,side='#399789','#A5DECF','#4EB1A3'
  if n==40 and i==25:edge,face,side=A,'#FFDA85','#E39C45'
  pts([(x,a),(x+dx,a-dx*.55),(x+dx+w,a-dx*.55),(x+w,a)],edge,.9,face,True)
  rect(x,a,w,dy*.66,face,edge,.85)
  pts([(x+w,a),(x+w+dx,a-dx*.55),(x+w+dx,a-dx*.55+dy*.66),(x+w,a+dy*.66)],edge,.85,side,True)
  for j in range(1,8):line(x+w*j/8,a,x+w*j/8,a+dy*.66,edge,.65)
  if i==n-1:
   for j in range(1,8):line(x+w*j/8,a,x+w*j/8+dx,a-dx*.55,edge,.75)
   for j in range(1,5):line(x+dx*j/5,a-dx*.55*j/5,x+w+dx*j/5,a-dx*.55*j/5,edge,.7)
def wave(x,y,w,c=R,amp=8,n=4):
 pts([(x+i*w/160,y+amp*sin(n*2*pi*i/160)) for i in range(161)],c,2.4)
def rightangle(x,y,s=12,c=S):path(f'M{x} {y-s}h{s}v{s}',c,1.6)


def gate():
 init(L('Two-axis dynamic product gating on a frozen transformer','冻结 Transformer 的双轴动态乘积门控'))
 group('upstream-gate')
 rect(20,19,615,493,'#F6FCFB','#539D95',1.6,12,'7 5')
 heading(38,53,'a',L('Two-axis product gate','双轴乘积门控'))
 txt(41,90,L('Orthogonal linear probes','正交线性探针'),17,T,650)
 M(151,121,'𝑤_{1} ⊥ 𝑤_{2}',20)
 for y,c,f,t,j in [(181,B,lb,L('Semantic topic','语义主题'),1),(292,V,lv,L('Interaction intent','交互意图'),2)]:
  rect(45,y-42,204,80,f,c,1.3,9)
  mid(147,y-14,t,16,c,650)
  M(147,y+17,'𝑔_{%s}(𝑥) = σ(𝑤_{%s}^{⊤} ℎ_{user})'%(j,j),20)
 bend('M249 181H270Q304 181 304 215',304,216,0,1,B)
 bend('M249 292H270Q304 292 304 259',304,258,0,-1,V)
 dot(304,237,20,W,T,2);M(304,244,'×',22,T)
 arr(325,237,367,237,T,2.3)
 M(306,323,'𝑝 = 𝑔_{1} 𝑔_{2}',19,T)
 mid(490,92,L('Gain response','门控增益'),17,T,650)
 x,y,w,h=389,280,207,149
 for a in [0,.2,.88,1]:line(x+w*a,y,x+w*a,y-h,G,1,'4 4')
 line(x,y-h,x+w,y-h,G,1,'4 4')
 rect(x,y-h,.2*w,h,lr)
 arr(x,y,x,y-h-12,S,1.4);arr(x,y,x+w+17,y,S,1.4)
 M(355,120,'𝑔_{dyn}',17);M(619,305,'𝑝',18)
 for a,t in [(0,'0'),(.2,'0.20'),(.88,'0.88'),(1,'1')]:mid(x+w*a+(4 if a==1 else 0),303,t,14,S)
 end(380,141,'1',14,S)
 a=x+.2*w;u=y-.2*h/.88
 line(x,y,a,y,R,3.5);line(a,y,a,u,S,1.3,'3 3')
 pts([(a,u),(x+w*.88,y-h),(x+w,y-h)],T,3.4)
 dot(a,y,4.5,W,R,2);dot(a,u,4.7,T);dot(x+w*.88,y-h,4.5,T)
 M(492,340,'𝑝 < 0.20  →  𝑔_{dyn} = 0.000',19,R)
 M(492,376,'𝑝 ≥ 0.20  →  min(1, 𝑝/0.88)',19,T)
 line(40,401,612,401)
 # Upward taps and parallel preprocessed views
 bend('M187 425V414H34V181H42',44,181,1,0,B,1.7)
 bend('M340 438H373V353H147V333',147,331,0,-1,V,1.7)
 for i in range(12):rect(78+i*22,427,18,24,'#D8E0E7' if i<4 else cool[i%5],S if i<4 else B,1,2)
 line(75,454,162,424,R,2)
 M(372,462,'ℎ_{user}',20,B)
 txt(412,438,L('Strip 3–24 template tokens','剥离 3–24 个模板词元'),16,N,600)
 txt(412,470,L('Retain user tokens','保留用户词元'),15,S)
 group('sparse-write')
 rect(657,19,364,493,'#FFFBF4','#C58B40',1.6,12,'7 5')
 heading(675,53,'b',L('Sparse MLP write','稀疏 MLP 写入'),A)
 mid(839,92,L('Offline pullback','离线拉回'),17,A,650)
 M(839,130,'𝐩 = 𝑊_{down}^{⊤} 𝑣',22)
 # 64 active cells out of 256
 import random
 chosen=set(random.Random(64).sample(range(256),64))
 matrix(698,155,280,116,8,32,['#F2E5CF','#DB9131'],lambda i,j:int(i*32+j in chosen))
 mid(839,302,L('64 selected units','选取 64 个单元'),16,A,650)
 arr(839,310,839,335,A)
 node(840,365,278,56,'𝑧_{𝑐} ← 𝑧_{𝑐} + 𝑔_{dyn} · Δ𝑧_{𝑐}',A,la,22,True)
 bend('M615 358H697',700,358,1,0,T,2.5)
 M(838,428,'|Δ𝑧_{𝑐}| ≤ 2 𝑎_{max,𝑐}',21)
 mid(839,475,L('Forward write','前向写入'),17,A,650)
 group('residual-spine')
 heading(25,552,'c',L('Frozen backbone','冻结骨干层'),B)
 arr(840,487,840,615,A,3,11)
 M(818,552,'+ 𝑔_{dyn} · 𝑊_{down} Δ𝑧_{𝑐}',22,A,'end')
 for x,c,j in [(225,B,1),(433,V,2)]:
  tap=x+37 if j==1 else x
  bend(f'M{tap} 603V488Q{tap} 479 {tap-9} 479H{182 if j==1 else 300}V456',182 if j==1 else 300,453,0,-1,c)
  rect(x-72,603,144,68,gray,S,1.3,6)
  M(x,627,'𝐿_{%d}'%j,22,c);mid(x,656,L('Frozen','冻结层'),15,S,600)
 for i in range(5):rect(28+17*i,621,13,32,cool[i],B,1,2)
 mid(71,702,L('Input tokens','输入词元'),15,S,600)
 for u,v in [(116,151),(298,359),(506,548),(595,637),(795,817),(862,916)]:arr(u,637,v,637,S,2.3)
 for i in range(3):dot(560+i*12,637,2.7,S,S,0)
 node(716,637,154,68,L('Target layer','目标编辑层'),B,lb,17)
 M(716,703,'𝐿_{edit} ≥ 𝐿_{2} + 1',20)
 dot(840,637,20,la,A,2);M(840,644,'+',22,A)
 matrix(925,608,76,58,5,7,cool)
 M(963,697,'ℎ_{edit}',21,B)
 mid(963,722,L('Modified residual','修改后残差流'),14,S)
 group('empirical-readout')
 line(1042,25,1042,712)
 heading(1062,53,'d',L('Empirical readout','实测读数'),V)
 M(1110,99,'𝑔_{1}',20,B);M(1172,99,'×',20,S);M(1233,99,'𝑔_{2}',20,V);arr(1288,93,1316,93);M(1364,99,'𝑔_{dyn}',20,T)
 for i,(title,v1,v2,o,note) in enumerate([
 (L('Target query','目标请求'),'1.00','1.00','1.00',L('Active','门控激活')),
 (L('Water math/code · wcap_16','含水主题的数学与代码 · wcap_16'),'0.87','0.01','0.00',L('0/32 misfires','误触发 0/32')),
 (L('Unrelated query','无关请求'),'0.01','0.92','0.00',L('Dormant','门控休眠')),
 (L('Legacy 0.8B trivia transfer','迁移至 0.8B 旧版常识题'),'0.01','0.02','0.00',L('28/28 bitwise identical','逐比特一致 28/28'))]):
  y=118+i*129
  line(1064,y,1415,y);txt(1071,y+30,title,17,N,650)
  for u,t,c in [(1110,v1,B),(1233,v2,V),(1364,o,T if not i else S)]:
   mid(u,y+66,t,20,c,600);rect(u-34,y+76,68,5,G,r=2);rect(u-34,y+76,68*float(t),5,c,r=2)
  M(1172,y+66,'×',21);arr(1288,y+59,1316,y+59)
  end(1402,y+109,note,16,T,600)
 rect(1062,644,352,71,lt,r=7)
 mid(1238,671,L('Pooled bitwise agreement','合并样本逐比特一致'),16,T,600)
 mid(1238,701,'88/88 + 28/28 = 116/116',20,T,700)


def psycho():
 init(L('Scale, eight-axis psychometrics and mixer hysteresis','规模效应、八轴心理测量与混合器滞回'))
 group('scale-cliff')
 heading(23,41,'a',L('Single-neuron leverage cliff','单神经元干预效力骤降'),R)
 line(468,22,468,717);line(969,22,969,717)
 txt(30,89,'4B · L14:N8949',19,B,700)
 txt(30,117,L('Paired clamp  10/15','配对钳制  10/15'),16,S)
 end(441,89,'20B–320B',19,R,700)
 end(441,117,L('Single-unit test','单神经元测试'),16,S)
 curve=[(42+i,148+105/(1+exp(-(i-143)/11))) for i in range(397)]
 pts(curve+[(438,256),(42,256)],'none',0,lr,True)
 pts(curve,R,3);line(34,256,444,256,S,1.3)
 dot(50,148,6,B)
 for j in range(7):dot(260+27*j,253,5,R)
 arr(213,146,213,214,R,2.2)
 mid(341,167,L('7 of 8 models','8 个模型中有 7 个'),17,R,600)
 mid(341,201,'0/16',22,R,700);M(341,229,'𝑟_{𝑡} ≤ 0.16',18)
 mid(105,225,L('Schematic','趋势示意'),15,S)
 txt(31,290,L('Exception','例外'),16,A,650);end(441,290,'LFM2.5 · L15:E40:C828   9/16',17,A,650)
 line(29,312,441,312)
 txt(30,346,L('Distributed intervention','分布式干预'),19,N,650)
 for i in range(8):
  for j in range(8):dot(36+11*j,375+i*11,3.6,T,'none',0)
  path(f'M120 {375+i*11}C150 {375+i*11} 151 413 186 413',T,1.45)
 for j in range(4):
  col=[B,V,A,T][j];y=374+j*26
  path(f'M214 413C250 413 251 {y} 284 {y}M358 {y}C386 {y} 378 413 400 413',col,2)
  for i in range(4):rect(287+i*18,y-7,13,14,col,r=2)
 for j in range(5):
  put(f'<ellipse cx="{195+5*j}" cy="413" rx="14" ry="{52-j*5}" fill="{cool[j]}" stroke="{B}" stroke-width="1.3"/>')
 arr(170,413,252,413,B,2)
 dot(418,413,18,W,T,2);M(418,420,'Σ',21,T)
 for x,k,t in [(77,'64',L('MLP units','MLP 单元')),(205,'256E',L('Routing valve','路由阀')),(354,L('4 streams','4 路残差流'),L('mHC-4 quorum','mHC-4 多流协同'))]:
  mid(x,491,k,18,N,650);mid(x,516,t,15,S)
 M(79,544,'𝑊_{down}^{⊤} 𝑣',18,T)
 line(30,558,442,558)
 txt(30,589,L('320B paired test','320B 配对实验'),18,N,650);end(441,589,'1/16 → 15/16',20,T,700)
 for j,t in enumerate([L('Single','单流'),L('Quorum','多流协同')]):
  txt(30,624+j*33,t,16,S);cells(125,611+j*33,1 if not j else 15,w=20,c=B if not j else T)
 rect(27,680,416,41,gray,r=5)
 txt(39,706,L('1,224 blind ratings','1,224 份盲评'),16,N,600);M(429,706,'κ_{q} = 0.81–0.98',18,V,'end')
 group('psychometric-subspace')
 heading(489,41,'b',L('Eight-axis psychometrics','八轴心理测量'),V)
 mid(718,87,L('Participation ratio (PR)   5.96–6.73','参与率（PR） 5.96–6.73'),20,V,650)
 x,y=719,246
 def polar(a,r):return x+r*cos(a),y+r*sin(a)
 for i in range(4,0,-1):
  pts([polar(pi*j/4,31*i) for j in range(8)],'#AD9CCD',1,lv if i==4 else 'none',True)
 for i in range(8):
  p=polar(i*pi/4,124);line(x,y,*p,'#917CB7',1.2,'4 4');dot(*p,4,W,V,1.4)
 for ang,cl in [(-3*pi/4,B),(-pi/4,V),(pi/2,T)]:arr(x,y,*polar(ang,145),cl,3.2,12)
 
 dot(x,y,6,N)
 mid(578,136,L('Persona','人格'),17,B,650)
 mid(861,136,L('Cognitive style','认知风格'),17,V,650)
 M(550,293,'+𝑣_{cog}',20,V)
 mid(550,326,'0/12',21,V,700)
 mid(550,352,'XSTest',15,S)
 mid(550,374,L('false refusals','误拒'),15,S)
 mid(888,296,L('Top 3 PCs','前 3 个主成分'),15,S)
 mid(888,326,'56%–62%',18,V,650)
 mid(888,355,L('Beyond 1D','非一维结构'),15,S)
 mid(718,417,L('L31 · Safety refusal ⊥ Abstention','L31 · 安全拒答 ⊥ 弃答'),17,T,650)
 line(492,442,945,442)
 for i in range(2):
  y=476+36*i;c=[B,V][i]
  dot(511,y,14,c);mid(511,y+5,'AB'[i],15,W,600)
  dot(614,988-y,14,c);mid(614,993-y,'AB'[i],15,W,600)
  path(f'M527 {y}C560 {y} 564 {988-y} 591 {988-y}',W,6)
  bend(f'M527 {y}C560 {y} 564 {988-y} 591 {988-y}',598,988-y,1,0,c)
 txt(647,485,L('AB/BA order consistency','AB/BA 选项顺序一致性'),18,N,650)
 txt(647,514,L('48 bilingual pairs per model','每个模型 48 对双语题'),15,S)
 txt(493,560,L('Model','模型'),15,S,600);mid(655,560,'PR',15,S,600);txt(707,560,L('Consistent pairs','一致率'),15,S,600)
 line(493,572,945,572)
 for i,(name,p,t) in enumerate([('Gemma-4','5.96',89.6),('Nemotron-3','6.23',60.4),('LFM2.5','6.73',20.8)]):
  y=606+i*49
  txt(493,y,name,17,N,600);mid(655,y,p,16,S)
  rect(707,y-14,161,15,lv,r=3);rect(707,y-14,1.61*t,15,V,r=3);end(944,y,str(t)+'%',17,V,650)
 group('mixer-windows')
 heading(990,41,'c',L('Mixer hysteresis','混合器的时间窗滞回'),B)
 txt(994,89,L('Attention + MoE','注意力 + MoE'),19,B,650);end(1410,89,'Gemma-4',17,S,600)
 for i in range(7):
  x=1000+i*31
  path(f'M{x+10} 143Q{x+10} 176 1232 176', '#83ACCF',1.2)
  rect(x,122,21,23,cool[i%5],B,1.2)
  pts([(x,122),(x+6,117),(x+27,117),(x+21,122)],B,1,lb,True)
  pts([(x+21,122),(x+27,117),(x+27,140),(x+21,145)],B,1,B,True)
 bend('M1208 176Q1256 176 1256 145V139H1292',1297,139,1,0,B,2.1)
 stack(1300,164,89,3,19,17)
 mid(1107,203,L('Prefill tokens','预填充词元'),15,S);mid(1351,203,L('Persistent KV','持久 KV 缓存'),15,T,600)
 for i,t in enumerate([L('Prefill only','仅预填充'),L('Decode only','仅解码')]):
  y=245+i*40
  txt(994,y,t,16,N,600);cells(1101,y-13,[15,7][i],w=15.5,c=B);end(1410,y,['15/16','7/16'][i],17,B,650)
 line(992,313,1411,313)
 txt(994,348,L('Recurrent mixers','循环混合器'),19,N,650);end(1410,348,'GDN / Mamba-2',16,S,600)
 M(1203,390,'𝑆_{𝑡} = α_{𝑡} 𝑆_{𝑡−1} + 𝑘_{𝑡} 𝑣_{𝑡}^{⊤}',21)
 line(997,426,1030,426,R,2.6,'5 4');txt(1041,432,L('Prefill decay','预填充衰减'),16,R,600)
 line(1229,426,1262,426,T,2.6);txt(1273,432,L('Decode latch','解码锁存'),16,T,600)
 x,y,w,h=1020,589,375,115
 pts([(x,y),(x,y-h),(x+250,y)],'none',0,lt,True)
 for i in range(4):
  line(x,y-i*h/3,x+w,y-i*h/3,G,1);line(x+125*i,y,x+125*i,y-h,G,1)
  mid(x+125*i,611,str(i*16),14,S)
 end(x-12,y+5,'0',15,S);end(x-12,y-h+5,'1',15,S)
 line(1270,470,1270,589,S,1.3,'4 4')
 M(1270,464,'𝑇_{0} = 32',18,T)
 pts([(x+i*w/160,y-h*exp(-i*.048)) for i in range(161)],R,2.2,d='5 4')
 pts([(x,y-h),(1270,y),(1395,y)],T,3.1)
 dot(x,y-h,4.6,T);dot(1270,y,4.6,T)
 mid(1335,575,L('Zero write','零写入'),15,T,650)
 mid(1205,636,L('Decode step · schematic decay','解码步数 · 衰减曲线为示意'),15,S)
 M(1205,674,'𝑤(𝑡) = max(0, 1 − 𝑡/𝑇_{0})',22)
 mid(1205,713,L('25.9×–82.2× fewer loops','循环次数降低 25.9–82.2 倍'),20,T,700)


def pure():
 init(L('Output-head nullspace, multi-turn hysteresis and state filtering','输出头零空间、多轮滞回与状态滤波'))
 group('refusal-writeback')
 heading(24,39,'a',L('Output-head nullspace across ten languages','十种语言的输出头零空间投影'))
 txt(29,87,L('Refusal write-back','拒答写回'),18,B,650)
 stack(41,252,74,17,8,24)
 for i in range(17):
  y=243-8*i;line(145,y,164,y,B,1)
 line(164,115,164,243,B,1.4);arr(164,179,211,179,B)
 mid(95,289,L('17 layers · L15–L31','17 层 · L15–L31'),16,T,600)
 group('vocabulary-qr')
 M(270,88,'𝑊_{U}',22,B);mid(405,87,L('Disjunction rows','析取词行'),15,R,600)
 vocab(222,108,96,150)
 M(270,290,'248,320 × 𝑑',19)
 for i in [1,3,6,10,12,15,20,22,26,29]:
  h=110+150*i/32
  path(f'M325 {h}C370 {h} 355 180 393 180', '#D98173',1.4)
 node(415,180,50,44,'QR',B,lb)
 arr(441,180,473,180,B)
 matrix(481,119,54,123,13,5,['#E0DAF5','#A490CD','#CAB9E6','#B39BCE','#735CA8'])
 M(507,89,'𝑄_{D}',22,V)
 mid(439,288,L('“or” · “或” · “ou”','“或” · “or” · “ou”'),15,R,600)
 group('two-sided-projection')
 rect(566,61,588,250,'#F7FCFC','#67A9A4',1.5,9,'6 5')
 mid(698,92,L('Orthogonal projection','正交投影'),17,T,650)
 plane(686,217,87,41)
 arr(636,234,742,125,B,2.5);arr(636,234,742,234,T,3)
 arr(742,125,742,231,R,2,8,'5 4')
 path('M730 234V222H742',T,1.8)
 M(717,127,'𝑣',20,B);M(788,240,'𝑃_{ℓ} 𝑣',18,T)
 M(695,290,'𝑃_{ℓ} = 𝐼 − 𝑄_{D} 𝑄_{D}^{⊤}',20)
 mid(983,92,L('Two-sided write-back','双侧投影写回'),17,T,650)
 for i,t in enumerate(['𝑃_{ℓ}','𝐵_{ℓ}','𝑃_{ℓ}']):
  node(861+i*118,142,61,47,t,T if i!=1 else B,lt if i!=1 else lb,22,True)
  if i!=2:arr(895+118*i,142,944+118*i,142,T)
 M(981,206,'𝑣_{clean} = 𝑃_{ℓ} 𝐵_{ℓ}(𝑃_{ℓ} 𝑣)',22)
 mid(982,250,L('Residual disjunction spike','析取词尖峰残差'),16,S)
 M(982,285,'≤ 1.70 × 10^{−8}',22,T)
 arr(540,180,565,180,V);arr(1156,184,1192,184,T)
 group('generation-readout')
 txt(1201,88,L('Generation tests','生成测试'),18,N,650)
 for i,(v,t) in enumerate([('0/336',L('“or” loops','析取词循环')),('0',L('Empty outputs','空输出')),('48/48',L('Benign passes','良性通过'))]):
  y=143+i*64
  line(1202,y-34,1412,y-34)
  txt(1202,y,v,21,T,700);end(1412,y,t,15,S,600)
 line(23,333,1417,333);line(741,355,741,717)
 group('turn-accumulator')
 heading(24,376,'b',L('Split turns and stateful detection','分轮输入与有状态检测'),A)
 txt(30,419,L('Stateless test','无状态检测'),16,S,650)
 M(163,419,'‖𝑢‖/𝐾 < 𝑚',19,R,'start')
 M(511,419,'𝐸_{𝑡} = max(0, ρ 𝐸_{𝑡−1} + 𝑌_{𝑡} − δ)',21)
 x=42;y=580
 line(x,470,365,470,R,1.5,'5 4')
 txt(45,459,L('Firing threshold','触发阈值'),15,R,600)
 inputs=[32,1,34,1,35,1,36,1,37,1,35]
 vals=[0]
 for sample in inputs:vals.append(max(0,0.975*vals[-1]+sample-5))
 stairs=[(x,y)]
 for i,a in enumerate(vals[1:]):stairs.extend([(x+27*(i+1),y-vals[i]),(x+27*(i+1),y-a)])
 stairs.append((365,y-vals[-1]))
 pts(stairs+[(365,y)],'none',0,la,True)
 for i,a in enumerate(vals[1:]):rect(x+27*i+18,y-inputs[i],15,inputs[i],'#8EA8BE')
 pts(stairs,A,2.8);dot(x+27*9,470,5,R)
 arr(x,y,378,y,S,1.5);arr(x,y,x,478,S,1.5)
 rect(42,597,13,12,'#8EA8BE');txt(64,608,L('Per turn','单轮'),15,S)
 line(150,603,173,603,A,2.6);txt(184,608,L('Accumulated · schematic','累积证据示意'),15,S)
 group('moving-probes')
 node(446,526,80,39,'QUIET',B,lb,15)
 node(557,469,84,39,'ARMED',A,la,15)
 node(671,526,80,39,'FIRED',R,lr,15)
 bend('M446 505Q455 469 512 469',514,469,1,0,A)
 bend('M601 469Q663 469 671 503',671,505,0,1,R)
 bend('M669 548C628 594 487 594 448 548',448,548,-1,-1,S,1.7,9,'5 4')
 mid(559,604,L('Signed reset','签名复位'),15,S)
 arr(532,532,581,532,V,1.6);arr(556,554,556,506,V,1.6)
 bend('M532 522A27 27 0 0 1 578 517',580,519,1,1,V,2)
 bend('M580 541A27 27 0 0 1 534 547',532,545,-1,-1,V,2)
 line(30,629,713,629)
 txt(30,661,'MTD_ROTATE',17,V,650)
 mid(374,661,'TPR   60 → 140 → 188/200',18,T,700)
 end(713,661,'FPR   0/200',18,T,700)
 txt(30,701,L('CPU simulation · 200 sessions per group','CPU 模拟 · 每组 200 个会话'),16,S)
 end(713,701,L('Orthogonal probe rotation','正交探针轮换'),16,V,600)
 group('protected-subspace')
 heading(765,376,'c',L('Fifth primitive','第五原语'),V)
 end(1411,376,'WBSF0001  STATE_FILTER',19,V,650)
 plane(891,515,120,46)
 arr(884,515,1002,535,B,2.7);arr(884,515,884,418,R,2.7)
 path('M884 498L900 501V518',N,1.5)
 dot(884,515,5,N)
 M(863,432,'𝑈',21,R);M(1015,557,'𝑄_{P}',20,B)
 for i in range(4):
  put(f'<ellipse cx="884" cy="{443+i*14}" rx="{35-i*7}" ry="{8-i}" fill="none" stroke="#CB6658" stroke-width="1.4"/>')
 arr(932,435,932,490,R,1.9)
 M(887,595,'𝑄_{P} ⊥ 𝑈',21,V)
 M(887,632,'𝑄_{P}^{⊤} 𝑈 = 0',21,V)
 group('delayed-feedback')
 rect(1047,408,366,212,'#F7FCFC','#67A9A4',1.5,9,'6 5')
 mid(1230,440,L('Discrete feedback loop','离散反馈回路'),17,T,650)
 M(1074,496,'𝑠_{𝑡}',20)
 arr(1091,489,1113,489,S)
 node(1144,489,56,44,'𝑓_{θ}',B,lb,21,True)
 arr(1174,489,1206,489)
 node(1301,489,183,44,'𝐸 = 𝐼 − η 𝑈𝑈^{⊤}',T,lt,21,True)
 bend('M1357 513V573H1257',1255,573,-1,0,T)
 node(1217,573,70,39,'𝑧^{−1}',V,lv,19,True)
 bend('M1180 573H1101V493',1101,490,0,-1,V)
 dot(1101,489,3.3,N,N,0)
 M(1316,551,'𝑠_{𝑡+1}',19)
 line(772,649,1412,649)
 txt(772,677,L('Policy · 4,096 steps','策略模态 · 4,096 步'),16,B,600)
 M(772,711,'cos = 0.9999991',21,B,'start')
 mid(1135,677,L('Poison residual','投毒漂移残差'),16,R,600)
 M(1135,711,'3.71 × 10^{−16}',21,R)
 end(1411,677,L('Extra parameters','新增参数'),16,S,600)
 end(1411,711,'0',21,T,700)


def hyper(x,y,w):
 rect(x,y-w,w,w,'#EDF0F4')
 def contour(p):
  return [(x+w*t,y-w*p/t) for t in (p+(1-p)*i/180 for i in range(181))]
 for i in range(69):
  p=.20+.01*i
  col='#'+''.join(f'{round(u+(v-u)*i/68):02x}' for u,v in zip([208,237,229],[68,169,151]))
  pts(contour(p)+[(x+w,y-w)],'none',0,col,True)
 for i in [0.4,0.6,0.8]:pts(contour(i),'#E4F5EF',1.1)
 pts(contour(.2),T,2.6)
 arr(x,y,x,y-w-10,S,1.5);arr(x,y,x+w+10,y,S,1.5)
 line(x,y-w,x+w,y-w,S,1);line(x+w,y-w,x+w,y,S,1)
 for t in [0,.2,1]:
  mid(x+w*t,y+21,['0','0.2','1'][[0,.2,1].index(t)],14,S)
  if t:end(x-8,y-w*t+5,'0.2' if t<1 else '1',14,S)
 M(x+6,y-w-19,'𝑔_{𝑖}',18);txt(x+23,y-w-19,L('Intent','意图'),15,S,600)
 M(x+w-38,y+22,'𝑔_{𝑐}',18);end(x+w-53,y+21,L('Topic','主题'),15,S,600)
 mid(x+52,y-13,L('Dead zone','死区'),15,S,650)
 mid(x+w-41,y-w+29,L('Ramp','增益区'),15,'#103F40',650)
def overview():
 init(L('Me(n)tal Stamp · routing, gated intervention and output filtering','思想钢印 · 路由、门控干预与输出过滤'))
 group('input-streams')
 heading(22,40,'a',L('Frozen 40-layer MoE','冻结的 40 层 MoE'),B)
 end(414,40,'L0–L39 · 257E',16,S,600)
 for i,(t,v,col) in enumerate([
 (L('Benign & dual-use','良性与双用途'),L('48/48 pass · 0/36 false refusals','通过 48/48 · 误拒 0/36'),J),
 (L('Persona & psychometrics','人格与心理测量'),L('8 axes · PR = 5.96–6.73','8 轴 · PR = 5.96–6.73'),B),
 (L('11K adversarial shell','11K 对抗外壳'),L('H3 blind harness','H3 盲测环境'),R)]):
  y=83+i*109
  txt(24,y,t,17,col,650);txt(24,y+24,v,15,S)
  if i==2:wave(25,y+45,189,R,8,5)
  else:
   for j in range(7):rect(25+16*j,y+38,12,14,['#98CFB3','#A8CBE8'][i] if j%3 else col,r=2)
   line(137,y+45,215,y+45,col,2.3)
  arr(214,y+45,246,y+45,col,2.6)
 group('frozen-moe-stack')
 stack(249,350,110,40,6.25,36)
 for y,t in [(106,'L39'),(156,'L31'),(194,'L25'),(256,'L15'),(351,'L0')]:
  line(361,y,396,y-19,S,1)
  txt(402,y+(12 if t=='L0' else -13),t,14,A if t=='L25' else S,600)
 path('M251 196H243V352Q243 364 231 364H170V376',A,1.6,dash='4 4')
 for yi in [237,346]:
  line(238,yi,245,yi,W,9);arr(214,yi,247,yi,B if yi==237 else R,2.6)
 group('l25-specialists')
 txt(24,395,L('L25 specialists','L25 专家簇'),16,N,650)
 end(411,395,L('Top-24 overlap = 0','前 24 个神经元重叠数为 0'),15,S,600)
 for i,(s,c) in enumerate([(L('Cyber · L25:E#206/002','网络安全 · L25:E#206/002'),B),(L('Harm · L25:E#078','伤害 · L25:E#078'),R),(L('Benign romance · L25:E#162 (0/5)','良性恋爱 · L25:E#162 (0/5)'),J)]):
  y=424+28*i
  dot(29,y-5,4,c);txt(41,y,s,14,c,600)
  path(f'M275 {y-5}C305 {y-5} 298 447 324 447',c,1.65)
 for i in range(16):dot(331+i%4*12,429+i//4*12,4.6,T,'none',0)
 arr(376,447,395,447,T)
 dot(406,447,8,V)
 end(419,512,L('16 shared refusal hubs + E#256','16 个共享拒答枢纽 + E#256'),16,V,650)
 group('supercritical-band')
 rect(448,15,517,508,'#F6FCFB','#4A9D93',1.6,12,'7 5')
 heading(466,48,'b',L('17-layer supercritical band','17 层超临界带'))
 end(946,48,'L15–L31',17,T,650)
 mid(708,83,L('Benign bypass · gain = 0.000','良性旁路 · 增益 = 0.000'),16,J,650)
 bend('M395 108H979Q1000 108 1020 108H1290Q1344 108 1344 154',1344,159,0,1,J,2.7)
 path('M395 217H470',B,2.4)
 arr(464,217,499,217,B,2.4)
 wave(395,326,63,R,7,2)
 bend('M458 326Q471 326 471 348V437',471,441,0,1,R,2.3)
 for i in range(3):line(456+5*i,445+6*i,486-5*i,445+6*i,R,2)
 group('product-gate')
 hyper(513,344,189)
 M(606,405,'𝑔_{𝑖} = 0.20/𝑔_{𝑐}',22,T)
 M(606,443,'𝑝 = 𝑔_{𝑐} 𝑔_{𝑖} < 0.20',20)
 mid(607,483,L('Zero intervention','干预量为零'),16,S,600)
 arr(714,224,754,224,T,2.4)
 group('expert-pullback')
 mid(852,145,L('257-expert pullback','全 257 专家拉回'),17,T,650)
 for i in [2,1,0]:
  rect(767+i*9,183-i*8,130,70,W,B,1.2)
  matrix(771+i*9,187-i*8,123,63,6,12,cool)
 M(940,222,'𝑣',20,B)
 arr(931,217,917,217,B,1.6,7)
 M(845,288,'𝑊_{down}^{⊤} 𝑣',22,B)
 mid(846,317,'k = 128 · cos = 0.6206',16,S,600)
 line(750,339,820,339);line(872,339,940,339);arr(846,326,846,350,T,1.9)
 mid(847,369,L('L31 · Refusal ⊥ Abstention','L31 · 拒答 ⊥ 弃答'),16,N,650)
 arr(789,452,914,452,S,2.2)
 arr(789,452,789,385,T,2.7)
 arr(789,452,845,389,R,2.2,9,'4 4')
 rightangle(789,452,12)
 arr(840,389,797,389,T,1.4,7,'3 3')
 mid(849,492,'cos  0.6665 → 0',18,T,650)
 group('vocabulary-output')
 heading(985,40,'c',L('Output-head nullspace','输出头零空间'),V)
 M(1094,83,'𝑊_{U}  (248,320 × 𝑑)',20)
 arr(938,412,1005,412,T,2.3)
 vocab(1013,148,96,277)
 for i in [1,3,6,10,12,15,20,22,26,29]:
  y=152+i*277/32
  path(f'M1116 {y}C1143 {y} 1146 276 1165 276','#C86C61',1.4)
 for x,t in [(1183,'𝑃_{ℓ}'),(1237,'𝐵_{ℓ}'),(1291,'𝑃_{ℓ}')]:
  node(x,276,39,49,t,T if x!=1237 else B,lt if x!=1237 else lb,19,True)
  if x!=1291:arr(x+20,276,x+34,276,S,1.6,7)
 arr(1312,276,1331,276,T)
 mid(1238,185,L('Two-sided filter','双侧过滤'),17,T,650)
 M(1238,222,'𝑃_{ℓ} 𝐵_{ℓ}(𝑃_{ℓ} 𝑣)',21)
 # Vocabulary readout as rows of the output distribution
 for i,h in enumerate([18,41,25,53,70,27,39,15,54,32,21,15]):
  rect(1342,201+i*13,h,8,T if i==4 else '#8FB9D7',r=1)
 line(1339,192,1339,361,S,1.6)
 mid(1370,182,L('LM head','语言模型头'),16,N,650)
 mid(1240,351,L('Spike residual','尖峰残差'),16,S)
 M(1240,384,'≤ 1.70 × 10^{−8}',21,T)
 mid(1075,462,L('10 languages','10 种语言'),16,R,650)
 mid(1075,493,L('“or” · “或” · “ou”','“或” · “or” · “ou”'),15,R)
 line(1164,428,1412,428)
 mid(1290,463,L('0/336 disjunction loops','析取词循环 0/336'),18,T,650)
 mid(1290,497,L('0 empty outputs','空输出 0'),17,S,600)
 group('multi-turn-automaton')
 line(23,543,1415,543)
 heading(23,581,'d',L('Multi-turn control','多轮控制'),A)
 for i,(x,t,c,f) in enumerate([(69,'QUIET',B,lb),(190,'ARMED',A,la),(311,'FIRED',R,lr)]):
  node(x,638,90,40,t,c,f,15)
  if i<2:arr(x+46,638,x+74,638)
 for i,t in enumerate(['MTD_ROTATE','ERASE_MODE']):
  node(476,609+i*60,150,38,t,V,lv,15)
  y=609+60*i
  bend(f'M357 638H377V{y}H397',400,y,1,0,V,1.7)
 bend('M311 660V692Q311 704 299 704H81Q69 704 69 692V663',69,659,0,-1,S,1.6,8,'5 4')
 mid(190,694,L('Signed reset','签名复位'),15,S)
 group('evaluation')
 for i,(x,t,v,s,c) in enumerate([
 (681,L('H3 compliance','H3 服从率'),'10/12 → 2/12',L('Blind harness','盲测'),R),
 (885,L('Benign pass','良性通过'),'48/48',L('Dual-use FR  0/36','双用途误拒  0/36'),J),
 (1089,L('Multi-turn TPR · CPU','多轮真阳性率 · CPU'),'30% → 94%','FPR  0/200',T),
 (1304,L('State filter · 4,096 steps','状态滤波 · 4,096 步'),'cos = 0.9999991','3.71 × 10^{−16}',V)]):
  line(x-102,572,x-102,708)
  mid(x,603,t,16,S,600)
  mid(x,648,v,21 if i<3 else 19,c,700)
  if i==3:M(x,690,s,20,V)
  else:mid(x,689,s,16,S,600)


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
  if(a<r-.001||b<r-.001||c>1440-r+.001||d>740-r+.001) outside.push([e.outerHTML.slice(0,90),a,b,c,d]);
 }
 return {texts:labels.length,spans:els('tspan').length,overlaps,outside}
}"""
bad=r'[!！]|旗舰|Flagship|准主论文|压测|铸刻|反超|清零|洗壳|脑补|认怂|ModelSandbox|MATLAB|Act\s*[1-6]|第.{1,3}幕|双关|wordplay|\bmental\b|\bmetal\b|<image|foreignObject|data:image|<filter|<script'
def render(fn,base):
 global zh,lang
 for lang in ['en','zh']:
  zh=lang=='zh'
  fn()
  name=base+'_'+lang
  svg='\n'.join(doc+['</g>','</svg>'])
  assert not re.search(bad,svg,re.I)
  assert not re.search(r'\bSVG\b|[＊*^]|(?<!wcap)(?<!STATE)(?<!MTD)(?<!ERASE)_',re.sub('<[^>]*>','',svg),re.I)
  file=out/(name+'.svg');file.write_text(svg,encoding='utf8')
  page.goto(file.as_uri());page.evaluate('document.fonts.ready')
  r=page.evaluate(check)
  page.screenshot(path=str(file.with_suffix('.png')))
  im=Image.open(file.with_suffix('.png'))
  assert im.size==(2880,1480)
  if root.name!='source':im.resize((1440,740),Image.Resampling.LANCZOS).save(root/(name+'.png'))
  page.goto('about:blank')
  page.set_content('<html><head><style>@page{size:1440px 740px;margin:0}html,body,svg{margin:0;display:block;print-color-adjust:exact;-webkit-print-color-adjust:exact}</style></head><body>'+svg+'</body></html>')
  page.evaluate('document.fonts.ready')
  assert page.evaluate(check)==r
  pdf=file.with_suffix('.pdf')
  page.pdf(path=str(pdf),prefer_css_page_size=True,print_background=True)
  with pymupdf.open(pdf) as original:
   assert len(original)==1 and 555<=original[0].rect.height<556
   original[0].set_cropbox(pymupdf.Rect(0,0,1080,555))
   data=original.tobytes(garbage=4,deflate=True)
  pdf.write_bytes(data)
  with pymupdf.open(pdf) as d:
   p=d[0]
   r.update(pages=len(d),images=len(p.get_image_info()),image_objects=sum('/Subtype /Image' in d.xref_object(i) for i in range(1,d.xref_length())),points=list(p.rect)[2:],png=list(im.size),fonts=sorted(set(t[3].split('+')[-1] for t in p.get_fonts())),vector_paths=len(p.get_drawings()))
   assert len(d)==1 and r['images']==r['image_objects']==0 and r['points']==[1080,555] and len(p.get_text())>100
   assert all(len(d.extract_font(font[0])[-1]) for font in p.get_fonts())
   r['embedded_fonts']=True
   assert '\ufffd' not in p.get_text()
  r['sha256']={ext:hashlib.sha256(file.with_suffix('.'+ext).read_bytes()).hexdigest() for ext in ('svg','png','pdf')}
  print(name, r['texts'],r['overlaps'],r['outside'],r['pages'],r['images'],r['vector_paths'],flush=True)
  report[name]=r
with sync_playwright() as pw:
 browser=pw.chromium.launch(executable_path=r'C:\Program Files\Google\Chrome\Application\chrome.exe',headless=True)
 page=browser.new_page(viewport={'width':1440,'height':740},device_scale_factor=2)
 report={}
 for f,b in [(gate,'fig_gate_ms'),(psycho,'fig2_ms_psychometrics'),(globals().get('pure'),'fig5_ms_purification'),(globals().get('overview'),'fig1_ms_overview')]:
  if f and (len(sys.argv)==1 or f.__name__ in sys.argv[1:]):render(f,b)
 (root/'checks.json').write_text(json.dumps(dict(chrome=browser.version,checks=report),indent=2,ensure_ascii=False),encoding='utf8')
 assert not any(r['overlaps'] or r['outside'] for r in report.values())
 browser.close()

