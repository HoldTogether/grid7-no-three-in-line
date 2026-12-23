"""Independent arithmetic checks and full clean Lean kernel rebuild."""
from pathlib import Path
import hashlib,itertools,os,sys,subprocess as sp,tempfile,re
home=Path(__file__).resolve().parent
mods='Direct75 WidthBoard75 ParityBlock75 ParityMove75 EnergyMath75 EnergyDense75 EnergyCount75 EnergyWidth75 EnergyFour75'.split()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def arithmetic():
 G=list(itertools.product(range(7),repeat=3))
 dirs=list(itertools.product(range(1,7),repeat=2))
 def standard(x):
  return min(tuple(sorted(min(k*z%7,(-k*z)%7)for z in x))for k in range(1,7))
 from collections import Counter
 classes=Counter(standard((1,b,c))for b,c in dirs)
 assert sorted(classes.items())==[((1,1,1),4),((1,1,2),12),((1,1,3),12),((1,2,3),8)]
 for x,y,z in G:
  a=sum((x+b*y+c*z)%7==0 for b,c in dirs)
  m=sum(i==0 for i in (x,y,z))
  assert a==5+m-7*(m*(m-1)//2)+49*(m==3)
 base=5*75*75+3*805+49*75-7*3*149
 assert base==31086>36*863
 # Max sum of squares of seven bins under the width-six restriction.
 def check(a,amount,top,bot):
  if amount>top*(7-len(a)) or amount<bot*(7-len(a)):return -1
  if len(a)==7:return sum(x*x for x in a)
  return max(check(a+[v],amount-v,v,bot)for v in range(bot,top+1))
 assert max(check([],75,m+6,m)for m in range(11))==861
 print('343 modular differences and orientations pass, narrow maximum 861. Directions',dict(classes),flush=True)
def main():
 if not __debug__:raise RuntimeError('Assertions required')
 assert set(sys.argv[1:])<={'--quick','--all','--lean'}
 for t in (home/'SHA256SUMS').read_text().splitlines():
  h,n=t.split('  ')
  assert n==Path(n).name and sha(home/n)==h,n
 arithmetic()
 if '--quick'in sys.argv:return
 exe=os.getenv('LEAN','lean')
 info=sp.check_output([exe,'--version'],encoding='utf8')
 print(info,flush=True)
 assert '4.37.0' in info
 with tempfile.TemporaryDirectory(prefix='energy7-')as tmp:
  d=Path(tmp)
  for m in mods:
   txt=(home/(m+'.lean')).read_text(encoding='utf8')
   assert not re.search(r'\b(sorry|admit|axiom|native_decide|extern|unsafe|implemented_by)\b',txt)
   (d/(m+'.lean')).write_text(txt,encoding='utf8',newline='\n')
   p=sp.run([exe,'-j1','-M2100','-s65536','-o',m+'.olean',m+'.lean'],cwd=d,env=dict(os.environ,LEAN_PATH='.',LEAN_NUM_THREADS='1'),stdout=sp.PIPE,stderr=sp.STDOUT,encoding='utf8')
   print(m,p.returncode,p.stdout[-740:],flush=True)
   assert p.returncode==0 and 'sorryAx' not in p.stdout and 'uses \'sorry\'' not in p.stdout
  assert "Energy.fourWays' depends on axioms: [propext, Classical.choice, Quot.sound]" in p.stdout
 print('Verified fourWays in a clean directory',flush=True)
if __name__=='__main__':main()
