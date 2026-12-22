import Proofs.QuicMessageHashAlignment
import Proofs.QuicMessageHashARM64Header
namespace Quic.MessageHash.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
variable {base delta a p : Address} {s t u : State}


structure Ready (base : Address) (s t : State) (i : Nat) : Prop extends At base s t 30 (4+8*i) where
  src : reg t 1 = offset (tls s) (616+8*i)
  dst : reg t 0 = offset (tls s) (732+8*i)
  count : reg t 2 = BitVec.ofNat 64 (32-8*i)

theorem scratchRead (m : Memory) (sp v : Address) :
    ((m.write64 (sp+96) 32).write64 (sp+104) v).read64 (sp+96) = 32 := by
  have eq : ((m.write64 (sp+96) 32).write64 (sp+104) v).read64 (sp+96) =
      (m.write64 (sp+96) 32).read64 (sp+96) := by
    apply read64_agrees
    intro i hi
    apply write64_outside
    intro j hj same
    change offset sp 96 + BitVec.ofNat 64 i = offset sp 104 + BitVec.ofNat 64 j at same
    rw [addOffset,addOffset] at same
    have := offsetInj (by omega) (by omega) same
    omega
  exact eq.trans (word_roundtrip _ _ _)

def setupLog (base sp : Address) : List Event :=
  [⟨base+64,4,[]⟩,
   ⟨base+68,4,[]⟩,
   ⟨base+72,4,[]⟩,
   ⟨base+76,4,[(.write,sp+96,8)]⟩,
   ⟨base+80,4,[]⟩,
   ⟨base+84,4,[(.write,sp+104,8)]⟩,
   ⟨base+88,4,[]⟩,
   ⟨base+92,4,[]⟩,
   ⟨base+96,4,[]⟩,
   ⟨base+116,4,[(.read,sp+96,8)]⟩]

theorem branchTaken (a : Address) : ConditionHolds .NE
    {n := ((((a+732) ||| (a+616)) &&& 7#64)).msb,
     z := ((((a+732) ||| (a+616)) &&& 7#64) == 0), c := false, v := false} = true := by
  have h : (((a+732) ||| (a+616)) &&& 7#64) ≠ 0#64 := nonzeroAlignment a
  simp [ConditionHolds]
  exact h

theorem prepare (e : Entry base delta s) (h16 : At base s t 16 4) :
    ∃ v, Path base t ((setupLog base (stack s)).take 6) v ∧ At base s v 22 4 ∧
      reg v 1 = tls s+616 ∧ reg v 0 = tls s+732 ∧ v.mem.read64 (v.sp+96) = 32 := by
  let v16 := t
  have p16 := h16.run e (by decide) dec16 (op16_eq _ _)
  let v17 := op16 v16
  have h17 : At base s v17 17 4 :=
    ⟨h16.nextPC,h16.live,h16.sp,h16.bp,h16.stable,h16.out⟩
  have p17 := h17.run e (by decide) dec17 (op17_eq _ _)
  let v18 := op17 v17
  have h18 : At base s v18 18 4 :=
    ⟨h17.nextPC,h16.live,h16.sp,h16.bp,h17.stable,h17.out⟩
  have p18 := h18.run e (by decide) dec18 (op18_eq _ _)
  let v19 := op18 v18
  have h19 : At base s v19 19 4 :=
    ⟨h18.nextPC,h16.live,h16.sp,h16.bp,h18.stable,h18.out⟩
  have g19 : v19.mem.canWrite (v19.sp+96) 8 = true := by
    rw [h19.sp]
    exact h19.stable.write (e.writeStack 12 (by decide))
  have p19 := h19.run e (by decide) dec19 (op19_eq _ _ (h19.align e) g19)
  change Path base v19 [⟨base+76,4,[(.write,v19.sp+96,8)]⟩] (op19 v19) at p19
  rw [h19.sp] at p19
  let v20 := op19 v19
  have data20 : Stable s v20.mem ∧ Output s v20.mem 4 := by
    change Stable s (v19.mem.write64 (v19.sp+96) (reg v19 2)) ∧
      Output s (v19.mem.write64 (v19.sp+96) (reg v19 2)) _
    rw [h19.sp]
    exact scratch (k:=96) e h19.stable h19.out _ (by decide) (by decide)
  have h20 : At base s v20 20 4 :=
    ⟨h19.nextPC,h16.live,h16.sp,h16.bp,data20.1,data20.2⟩
  have p20 := h20.run e (by decide) dec20 (op20_eq _ _)
  let v21 := op20 v20
  have h21 : At base s v21 21 4 :=
    ⟨h20.nextPC,h16.live,h16.sp,h16.bp,h20.stable,h20.out⟩
  have g21 : v21.mem.canWrite (v21.sp+104) 8 = true := by
    rw [h21.sp]
    exact h21.stable.write (e.writeStack 13 (by decide))
  have p21 := h21.run e (by decide) dec21 (op21_eq _ _ (h21.align e) g21)
  change Path base v21 [⟨base+84,4,[(.write,v21.sp+104,8)]⟩] (op21 v21) at p21
  rw [h21.sp] at p21
  let v22 := op21 v21
  have data22 : Stable s v22.mem ∧ Output s v22.mem 4 := by
    change Stable s (v21.mem.write64 (v21.sp+104) (reg v21 2)) ∧
      Output s (v21.mem.write64 (v21.sp+104) (reg v21 2)) _
    rw [h21.sp]
    exact scratch (k:=104) e h21.stable h21.out _ (by decide) (by decide)
  have h22 : At base s v22 22 4 :=
    ⟨h21.nextPC,h16.live,h16.sp,h16.bp,data22.1,data22.2⟩
  refine ⟨v22,p16.trans (p17.trans (p18.trans (p19.trans (p20.trans p21)))),
    h22,congrArg (· + 616) h16.bp,congrArg (· + 732) h16.bp,?_⟩
  have len : reg v19 2 = 32 := rfl
  change ((t.mem.write64 (t.sp+96) (reg v19 2)).write64 (t.sp+104) (reg v21 2)).read64 (t.sp+96) = 32
  rw [len]
  exact scratchRead _ _ _

theorem setupPath (e : Entry base delta s) (h16 : At base s t 16 4) :
    ∃ u, Path base t (setupLog base (stack s)) u ∧ Ready base s u 0 := by
  obtain ⟨v22,pre,h22,src,dst,len⟩ := prepare e h16
  have p22 := h22.run e (by decide) dec22 (op22_eq _ _)
  let v23 := op22 v22
  have h23 : At base s v23 23 4 :=
    ⟨h22.nextPC,h22.live,h22.sp,h22.bp,h22.stable,h22.out⟩
  have p23 := h23.run e (by decide) dec23 (op23_eq _ _)
  let v24 := op23 v23
  have h24 : At base s v24 24 4 :=
    ⟨h23.nextPC,h22.live,h22.sp,h22.bp,h23.stable,h23.out⟩
  have p24 := h24.run e (by decide) dec24 (op24_eq _ _)
  let v29 := {v24 with pc := v24.pc+20}
  have taken : ConditionHolds .NE v24.pstate = true := by
    have args : reg v23 2 = (tls s+732 ||| tls s+616) := by
      change (reg v22 0 ||| reg v22 1) = _
      rw [dst,src]
    unfold v24 op23
    rw [args]
    exact branchTaken (tls s)
  rw [op24,if_pos taken] at p24
  have pc29 : v29.pc = offset base (4*29) := by
    change v24.pc+20 = _
    rw [h24.pc]
    exact addOffset base 96 20
  have h29 : At base s v29 29 4 := ⟨pc29,h22.live,h22.sp,h22.bp,h24.stable,h24.out⟩
  have get : v29.mem.canRead (v29.sp+96) 8 = true := by
    rw [h29.sp]
    exact h29.stable.keep.readable _ _ (e.readStack 12 (by decide))
  have p29 := h29.run e (by decide) dec29 (op29_eq _ _ (h29.align e) get)
  change Path base v29 [⟨base+116,4,[(.read,v29.sp+96,8)]⟩] (op29 v29) at p29
  rw [h29.sp] at p29
  refine ⟨op29 v29,pre.trans (p22.trans (p23.trans (p24.trans p29))),
    ⟨h29.nextPC,h22.live,h22.sp,h22.bp,h29.stable,h29.out⟩,src,dst,?_⟩
  change v22.mem.read64 (v22.sp+96) = _
  exact len

#print axioms setupPath
end Quic.MessageHash.ARM64
