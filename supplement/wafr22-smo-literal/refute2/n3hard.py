import run2, compare
T=[1,2,3,4,5]; H=[(i,i+1) for i in range(1,5)]; Vr=[(t,t) for t in T]
print('NO (width-5 chain):', run2.run(T,H,Vr,1,3), flush=True)
print('NO at n=2 check:', run2.run(T,H,Vr,1,2), flush=True)
print('YES (cycle):', run2.run(T,H+[(5,1)],Vr,1,3), flush=True)
