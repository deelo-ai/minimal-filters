par=lambda f: dict(S=2,d={(0,0):1,(1,0):0},fin=f,init=0)
one=lambda f: dict(S=1,d={(0,0):0},fin=f,init=0)
cases={
 'par2':[par({0}),par({1})],      # universal, neither alone universal
 'par2no':[par({0}),par({0})],    # not universal
 'u1n1':[one({0}),one(set())],    # universal (A1 alone)
 'n1':[one(set())],
 'u1':[one({0})],
}
