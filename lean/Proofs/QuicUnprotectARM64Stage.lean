import Proofs.QuicUnprotectARM64Scratch

namespace Quic.Unprotect.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


def stageLog (base : Address) (s : State) : List Event :=
  [⟨base+68,4,[]⟩,⟨base+72,4,[]⟩,⟨base+76,4,[]⟩,⟨base+80,4,[]⟩,
   ⟨base+84,4,[(.write,spot s 1712,8)]⟩,⟨base+88,4,[]⟩,⟨base+92,4,[(.write,spot s 1720,8)]⟩]

theorem stage (e : Entry os base s) (h : Checked base s t) :
    ∃ u, Path (win os) base t (stageLog base s) u ∧ u.pc = base+96 ∧ Held s u := by
  let v17 := t
  have c17 := h.pc
  have code := h.fixed.code e
  have p17 := one (s:=v17) (k:=17) code (by decide) c17 h.live (dec17 (win os)) (op17_eq _ _)
  let v18 := op17 v17
  have c18 : v18.pc = base+72 := by
    change v17.pc+4 = _
    rw [c17,BitVec.add_assoc];rfl
  have p18 := one (s:=v18) (k:=18) code (by decide) c18 h.live (dec18 (win os)) (op18_eq _ _)
  let v19 := op18 v18
  have c19 : v19.pc = base+76 := by
    change v18.pc+4 = _
    rw [c18,BitVec.add_assoc];rfl
  have p19 := one (s:=v19) (k:=19) code (by decide) c19 h.live (dec19 (win os)) (op19_eq _ _)
  let v20 := op19 v19
  have c20 : v20.pc = base+80 := by
    change v19.pc+4 = _
    rw [c19,BitVec.add_assoc];rfl
  have p20 := one (s:=v20) (k:=20) code (by decide) c20 h.live (dec20 (win os)) (op20_eq _ _)
  let v21 := op20 v20
  have c21 : v21.pc = base+84 := by
    change v20.pc+4 = _
    rw [c20,BitVec.add_assoc];rfl
  have a : v21.sp+96 = spot s 1712 := arg96 h.sp
  have perm : v21.mem.canWrite (v21.sp+96) 8 = true := by
    change t.mem.canWrite (v21.sp+96) _ = _
    rw [a,Quic.MessageHash.ARM64.writable h.fixed.stable.keep]
    exact e.stackWrite 1712 8 (by decide)
  have p21 := one (s:=v21) (k:=21) code (by decide) c21 h.live (dec21 (win os)) (op21_eq _ _ (stackAlign e h.sp) perm)
  let v22 := op21 v21
  have c22 : v22.pc = base+88 := by
    change v21.pc+4 = _
    rw [c21,BitVec.add_assoc];rfl
  have d1 : Changed s 1712 8 t.mem v22.mem := by
    unfold v22 op21
    simp only [a]
    exact stored e _ _ (by decide)
  have f := h.fixed.extend e d1 (by decide) (by decide)
  have p22 := one (s:=v22) (k:=22) (f.code e) (by decide) c22 h.live (dec22 (win os)) (op22_eq _ _)
  let v23 := op22 v22
  have c23 : v23.pc = base+92 := by
    change v22.pc+4 = _
    rw [c22,BitVec.add_assoc];rfl
  have b : v23.sp+104 = spot s 1720 := arg104 h.sp
  have perm2 : v23.mem.canWrite (v23.sp+104) 8 = true := by
    change v22.mem.canWrite (v23.sp+104) _ = _
    rw [b,Quic.MessageHash.ARM64.writable f.stable.keep]
    exact e.stackWrite 1720 8 (by decide)
  have p23 := one (s:=v23) (k:=23) (f.code e) (by decide) c23 h.live (dec23 (win os)) (op23_eq _ _ (stackAlign e h.sp) perm2)
  let v24 := op23 v23
  have c24 : v24.pc = base+96 := by
    change v23.pc+4 = _
    rw [c23,BitVec.add_assoc];rfl
  have d2 : Changed s 1720 8 v22.mem v24.mem := by
    unfold v24 op23
    simp only [b]
    exact stored e _ _ (by decide)
  change Path _ _ _ [⟨base+84,4,[(.write,v21.sp+96,8)]⟩] _ at p21
  change Path _ _ _ [⟨base+92,4,[(.write,v23.sp+104,8)]⟩] _ at p23
  rw [a] at p21
  rw [b] at p23
  refine ⟨v24,(p17.trans (p18.trans (p19.trans (p20.trans (p21.trans (p22.trans p23)))))),c24,h.live,h.sp,h.key,h.buf,h.pn,h.work,
    f.extend e d2 (by decide) (by decide),?_,?_,?_⟩
  · change reg t 24+3368 = _
    rw [h.work];rfl
  · change reg t 20+reg t 21+4 = _
    rw [h.buf,h.pn];rfl
  · rw [wordKept e d2 (by decide) (by decide) (by decide)]
    change (t.mem.write64 (v21.sp+96) 16).read64 _ = _
    rw [a,word_roundtrip]

end Quic.Unprotect.ARM64
