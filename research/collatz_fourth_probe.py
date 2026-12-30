import numpy as np
p=47/128
mu=np.ones(1)
for h in range(1,11):
 q=3**h; m=2*3**(h-1); z=np.arange(q,dtype=np.int64); out=np.zeros(q); u=z.copy()
 norm=(81/128)/(1-p**m)
 for g in range(1,min(m,750)+1):
  u=(2*u)%q
  idx=(u-1)//3
  out+=(norm*p**(g-1))*np.where(u%3==1,mu[idx],0)
 mu=out
 c=np.fft.ifft(np.fft.fft(mu)**2).real
 C=q*np.sum(c*c)
 print(h,q,round(mu.sum(),12),round(C,9),round(C**(1/h),9),round(q*mu.max(),6),flush=True)

