import Expected.QuicRandomARM64Caller
import Proofs.QuicRandomARM64Restore
namespace Quic.Random.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}



variable {m : Memory} {off n : Nat}

theorem Stable.keyBytes (h : Stable s m) (e : Entry base delta s) :
    collect m.read8 (key s) 32 = collect s.mem.read8 (key s) 32 := by
  apply List.map_congr_left
  intro i hi
  have small := List.mem_range.mp hi
  have bound := e.keyEnd
  have num := offsetNat (key s) i (by omega)
  have sep := e.keyFree (offset (key s) i) (by unfold Native.inside;omega)
  have eq := h.clearRead e (a:=offset (key s) i) ⟨sep.1,by unfold other;rw [counterNat e];omega,sep.2⟩
  simp only [Memory.read8,eq]

theorem startCount (e : Entry base delta s) :
    (start base s).mem.read64 (counter s) = s.mem.read64 (counter s) := by
  apply read64_agrees
  intro i hi
  apply savedAway s 6 (by decide)
  have limit := e.keyEnd
  have num := counterNat e
  have f := (e.keyFree (offset (counter s) i) (by unfold Native.inside;rw [offsetNat _ _ (by omega)];omega)).1
  intro j hj eq
  exact slotBusy e hj (eq ▸ f)

def endLog (base : Address) (s : State) : List Event :=
  [⟨base+40,4,[]⟩,⟨base+232,4,[]⟩] ++ restoreLog base (stack s)

theorem exitPath (e : Entry base delta s) (h : Head base s off 0 t) :
    ∃ out, Path base delta t (endLog base s) out ∧ out.mem = t.mem ∧ out.sp = s.sp ∧
      out.pc = reg s 30 ∧ out.status = .Running ∧
      (∀ i : Fin 11, reg out (BitVec.ofNat 5 (19+i.val)) = reg s (BitVec.ofNat 5 (19+i.val))) := by
  have code := h.stable.code e
  have p := one (s:=t) (k:=10) code (by decide) h.pc h.live (dec10 e) (op10_eq _ _)
  let a := {t with pc := t.pc+192}
  have eq : op10 t = a := by simp [op10,a];exact h.count
  rw [eq] at p
  have pc : a.pc = base+232 := by change t.pc+192 = _;rw [h.pc,BitVec.add_assoc];rfl
  have q := one (s:=a) (k:=58) code (by decide) pc h.live (dec58 e) (op58_eq _ _)
  have back : Written base s (op58 a) := by
    refine ⟨?_,h.live,?_,h.stable⟩
    · change a.pc+4 = _
      rw [pc,BitVec.add_assoc];rfl
    · change t.sp+96 = _
      rw [h.sp,buf,stack,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  obtain ⟨out,r,post⟩ := restorePath e back
  exact ⟨out,(p.trans q).trans r,post⟩

theorem CallRun.toRun {before body after} (h : CallRun base delta s before body after t) :
    Run base delta s before body after := by
  obtain ⟨a,b,p,n,r,k,q,l,pc,u,v,regs,_,rest⟩ := h
  exact ⟨a,b,t,p,n,r,k,q,l,pc,u,v,regs,rest⟩

theorem finishCall {log} (e : Entry base delta s)
    (run : (model base delta s).Result 0 (size s) (start base s) log t) :
    ∃ u, CallRun base delta s (prefixLog base s.sp) log (endLog base s) u := by
  have h : Head base s (0+size s) 0 t := run.done
  obtain ⟨out,r,mem,sp,pc,live,regs⟩ := exitPath e h
  refine ⟨out,_,_,prefixPath e,rfl,run.run,run.rounds,r,rfl,pc,live,sp,regs,?_,?_⟩
  · rw [mem];exact h.stable.keep
  rw [mem]
  refine ⟨?_,fun _ hp => h.stable.clearRead e hp⟩
  have count := run.counter
  have bytes := run.output
  simp only [Loop.segment,model,Nat.zero_add,startCount e] at count bytes
  exact ⟨bytes,count,h.stable.keyBytes e⟩

theorem completeCall (e : Entry base delta s) (f : Entry base delta t) (pub : Public s t)
    (step : ∀ off n a b, 0 < n → Head base s off n a → Head base t off n b →
      ∃ ev x y, (model base delta s).One off n a ev x ∧ (model base delta t).One off n b ev y) :
    ∃ before body after u v, CallRun base delta s before body after u ∧ CallRun base delta t before body after v := by
  have sizeEq := pub.2.2.2.1
  have right := startHead f
  rw [← sizeEq] at right
  obtain ⟨log,x,y,h,k⟩ := Loop.paired (m:=model base delta s) (l:=model base delta t)
    (off:=0) (n:=size s) (s:=start base s) (t:=start base t) step (startHead e) right
  obtain ⟨u,left⟩ := finishCall e h
  rw [sizeEq] at k
  obtain ⟨v,right'⟩ := finishCall f k
  refine ⟨_,_,_,u,v,left,?_⟩
  unfold endLog stack
  rw [pub.1]
  exact right'

#print axioms completeCall
end Quic.Random.ARM64
