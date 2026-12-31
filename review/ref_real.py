"""Referee: real-number constants in the 18g^3 estimates."""
from math import sqrt
lo=lambda f,C0:min(f(C0*1.01**i) for i in range(2000))
for g in range(2,200):
    a=lo(lambda C:g*g*(1.04*C**(2/3)-sqrt(2*C))-1.5*g-1.03,18); assert a>=.5
    assert a>=1.14*g*g-1.5*g-1.03-1e-9
    b=lo(lambda C:g*(2*C-2.25)/(2*sqrt(3*C)),18); assert b>=2.29*g>=2*g+.53
    assert g*(g+1)**2<=2.25*g**3
print("ok", 1.04**3<=1.125, 1/(4*sqrt(144))<=.03)
