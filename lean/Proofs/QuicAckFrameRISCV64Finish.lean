import Proofs.QuicAckFrameRISCV64Leave

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

def skipLog (b : Buffers) : List Event :=
  [⟨b.entry + 614,fetchWidth (address b.entry 614) 614,[]⟩]

def readyLog (b : Buffers) : List Event :=
  [⟨b.entry + 610,fetchWidth (address b.entry 610) 610,[]⟩,
   ⟨b.entry + 612,fetchWidth (address b.entry 612) 612,[]⟩]

theorem skipScope (e : Loaded l a) : Scoped .linuxRV a.b (skipLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  unfold skipLog
  refine Scoped.cons (g.observed (d := 614) (w := (fetchWidth (address a.b.entry 614) 614)) (by rw [len];have := (fw 614).2; omega) (fw 614).1 noAccess) ?_
  exact Scoped.empty

theorem readyScope (e : Loaded l a) : Scoped .linuxRV a.b (readyLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  unfold readyLog
  refine Scoped.cons (g.observed (d := 610) (w := (fetchWidth (address a.b.entry 610) 610)) (by rw [len];have := (fw 610).2; omega) (fw 610).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 612) (w := (fetchWidth (address a.b.entry 612) 612)) (by rw [len];have := (fw 612).2; omega) (fw 612).1 noAccess) ?_
  exact Scoped.empty

theorem skipFrame (e : Loaded l a) (p248 : At (a := a) l s 614) (c : Core a s) :
    ∃ t, Runs a (skipLog a.b ++ (answerLog a.b ++ exitLog a.b)) s t ∧
      Done 0 a (written (bytes a s) a.b.answer 0) t := by
  obtain ⟨r248,p249⟩ := one_addi e p248 (by decide) (src := 0) (dst := 10)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (0) rfl
  let u249 := regStep l.actualEntry 614 s 10 (0)
  change At (a := a) l u249 616 at p249
  have w248 : HasWord u249 10 (0) := word_set (validReg _ (by decide)) _
  have m249 : bytes a u249 = bytes a s := moveMem a s _ _ _ _
  obtain ⟨t,r,h⟩ := leave e p249 ⟨by rw [m249];exact c.saved,
      by rw [m249];exact c.stable,
      (c.sp.regKeep (by decide)),
      (c.state.regKeep (by decide)),
      (c.request.regKeep (by decide)),
      (c.answer.regKeep (by decide))⟩ 0 w248
  rw [m249] at h
  rw [skipLog,e.entry]
  exact ⟨t,r248.append r,h⟩

theorem finishFrame (e : Loaded l a) (p246 : At (a := a) l s 610) {xs : List UInt8}
    (q : Accum a x i 0 xs s) :
    ∃ t, Runs a (readyLog a.b ++ (answerLog a.b ++ exitLog a.b)) s t ∧
      Done 0 a (written (bytes a s) a.b.answer (BitVec.ofNat 64 (x.start+xs.length))) t := by
  have c := q.cursor.toCore
  have sub : dest a.b (x.start + xs.length) - a.b.state =
      BitVec.ofNat 64 (x.start + xs.length) := by unfold dest;bv_omega
  obtain ⟨r246,p247⟩ := one_sub e p246 (by decide) (lhs := 10) (rhs := 9) (dst := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ _ q.next c.state rfl
  rw [sub] at r246 p247
  let u247 := regStep l.actualEntry 610 s 10 (BitVec.ofNat 64 (x.start+xs.length))
  change At (a := a) l u247 612 at p247
  have w246 : HasWord u247 10 (BitVec.ofNat 64 (x.start+xs.length)) := word_set (validReg _ (by decide)) _
  have m247 : bytes a u247 = bytes a s := moveMem a s _ _ _ _

  obtain ⟨r247,p248⟩ := one_jal e p247 (dest := 616) (by decide) 4 rfl
    (pc_relative _ _ (by decide +kernel)) (by decide)
  have mem := (jumpMem a u247 l.actualEntry 612 (address l.actualEntry 616)).trans m247
  obtain ⟨t,r,h⟩ := leave e p248
    ⟨by rw [mem];exact c.saved,by rw [mem];exact c.stable,
      (c.sp.regKeep (by decide)).jump,(c.state.regKeep (by decide)).jump,
      (c.request.regKeep (by decide)).jump,(c.answer.regKeep (by decide)).jump⟩ _ w246.jump
  rw [mem] at h
  rw [readyLog,e.entry]
  exact ⟨t,(r246.append r247).append r,h⟩

end Quic.AckFrame.RISCV64
