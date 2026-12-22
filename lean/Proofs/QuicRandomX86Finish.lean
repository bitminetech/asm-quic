import Proofs.QuicRandomX86Restore
namespace Quic.Random.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Random.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


theorem finish {log} (e : Entry win base s)
    (run : (model win base s).Result 0 (size s) (start s) log t) :
    Run win base s (pre base s.regs.rsp) log (testLog base ++ popLog base s.regs.rsp) := by
  obtain ⟨p,_,ctr⟩ := beginPath e
  have h : Head base s (0+size s) 0 t := run.done
  obtain ⟨q,back⟩ := h.stopPath e
  obtain ⟨out,r,mem,sp,pc,live,regs⟩ := restorePath e back
  refine ⟨_,_,_,p,rfl,run.run,run.rounds,q.trans r,rfl,pc,sp,live,regs,?_⟩
  change out.mem = t.mem at mem
  rw [mem]
  refine ⟨?_,fun _ hp hc hd => h.stable.away e hp hc hd⟩
  have count := run.counter
  have bytes := run.output
  simp only [Loop.segment,model,Nat.zero_add,ctr] at count bytes
  exact ⟨bytes,count,h.stable.keyBytes e⟩

theorem complete (e : Entry win base s) (f : Entry win base t) (pub : Public s t)
    (step : ∀ off n a b, 0 < n → Head base s off n a → Head base t off n b →
      ∃ ev x y, (model win base s).One off n a ev x ∧ (model win base t).One off n b ev y) :
    ∃ before body after, Run win base s before body after ∧ Run win base t before body after := by
  have sizeEq := pub.2.2.2.1
  have right := (beginPath f).2.1
  rw [← sizeEq] at right
  obtain ⟨log,x,y,h,k⟩ := Loop.paired (m:=model win base s) (l:=model win base t)
    (off:=0) (n:=size s) (s:=start s) (t:=start t) step (beginPath e).2.1 right
  refine ⟨_,_,_,finish e h,?_⟩
  rw [sizeEq] at k
  rw [pub.1]
  exact finish f k

#print axioms complete
end Quic.Random.X86_64
