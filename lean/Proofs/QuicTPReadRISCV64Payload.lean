import Proofs.QuicTPReadRISCV64PayloadSites
import Proofs.QuicTPReadSpan

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open EthLib.Networking.Quic (Varint)
variable {q : Pending} {first : Address} {body : Wire} {id n : Varint}

def payloadLog (b : Buffers) : List Event :=
  [⟨address b.entry 248,fetchWidth (address b.entry 248) 248,[]⟩,
   ⟨address b.entry 250,fetchWidth (address b.entry 250) 250,[]⟩,
   ⟨address b.entry 254,fetchWidth (address b.entry 254) 254,[]⟩,
   ⟨address b.entry 256,fetchWidth (address b.entry 256) 256,[]⟩]

theorem payloadScope (e : Loaded l a) : Scoped .linuxRV a.b (payloadLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 248)
    (by change 248 + _ ≤ 1088;have := (fw 248).2;omega) (fw 248).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 250)
    (by change 250 + _ ≤ 1088;have := (fw 250).2;omega) (fw 250).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 254)
    (by change 254 + _ ≤ 1088;have := (fw 254).2;omega) (fw 254).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 256)
    (by change 256 + _ ≤ 1088;have := (fw 256).2;omega) (fw 256).1 noAccess) ?_
  exact .empty

def resumeLoopLog (b : Buffers) : List Event :=
  [⟨address b.entry 872,fetchWidth (address b.entry 872) 872,[]⟩,
   ⟨address b.entry 874,fetchWidth (address b.entry 874) 874,[]⟩]

theorem resumeLoopScope (e : Loaded l a) : Scoped .linuxRV a.b (resumeLoopLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 872)
    (by change 872 + _ ≤ 1088;have := (fw 872).2;omega) (fw 872).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 874)
    (by change 874 + _ ≤ 1088;have := (fw 874).2;omega) (fw 874).1 noAccess) ?_
  exact .empty

/-- Live operands shared by the known-field dispatch and the unknown-ID skip. -/
structure Payload (a : Invocation) (s : RAMMachine) (first : Address) (id n : Varint) : Prop where
  key : HasWord s 22 (BitVec.ofNat 64 id.val)
  len : HasWord s 23 (BitVec.ofNat 64 n.val)
  finish : HasWord s 24 (first + BitVec.ofNat 64 n.val)

theorem setupPayload (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 248 cur wire q)
    (remaining : Remaining a.b (bytes a a.initial) first body)
    (src : HasWord s 10 first)
    (len : HasWord s 23 (BitVec.ofNat 64 n.val))
    (tag : HasWord s 22 (BitVec.ofNat 64 id.val)) :
    ∃ t, Route engine .linuxRV a.b c ((payloadLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if 16 < id.val then 872 else 260) first body q ∧
      Payload a t first id n := by
  obtain ⟨r0,p1⟩ := one_add e h.pc (lhs := 0) (rhs := 10) (dst := 19) (by decide +kernel)
    (payloadOpDecode0 s (e.controls _ h.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 first rfl src rfl
  rw [show (0 : Address) + first = first by simp] at r0 p1
  let u := regStep l.actualEntry 248 s 19 first
  change At (a := a) l u 250 at p1
  have cursor : HasWord u 19 first := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 19) (rhs := 23) (dst := 24) (by decide +kernel)
    (payloadOpDecode1 u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ cursor (len.regKeep (by decide)) rfl
  let v := regStep l.actualEntry 250 u 24 (first + BitVec.ofNat 64 n.val)
  change At (a := a) l v 254 at p2
  have finish : HasWord v 24 (first + BitVec.ofNat 64 n.val) := word_set (validReg _ (by decide)) _
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 0) (dst := 5) (by decide +kernel)
    (payloadOpDecode2 v (e.controls _ p2.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 16 rfl
  rw [show (0 : Address) + sign_extend (m := 64) (16 : BitVec 12) = 16 by rfl] at r2 p3
  let w := regStep l.actualEntry 254 v 5 16
  change At (a := a) l w 256 at p3
  have limit : HasWord w 5 16 := word_set (validReg _ (by decide)) _
  have keep (j : Nat) (x : Address) (h19 : xreg j ≠ xreg 19)
      (h24 : xreg j ≠ xreg 24) (h5 : xreg j ≠ xreg 5) (r : HasWord s j x) : HasWord w j x :=
    ((r.regKeep h19).regKeep h24).regKeep h5
  have tag' := keep _ _ (by decide) (by decide) (by decide) tag
  have len' := keep _ _ (by decide) (by decide) (by decide) len
  have stage : LoopAt l a w 256 first body q := by
    refine ⟨p3,?_,?_,(cursor.regKeep (by decide)).regKeep (by decide),?_,?_,?_⟩
    · exact keep _ _ (by decide) (by decide) (by decide) h.sp
    · exact keep _ _ (by decide) (by decide) (by decide) h.conn
    · exact keep _ _ (by decide) (by decide) (by decide) h.stop
    · exact keep _ _ (by decide) (by decide) (by decide) h.seen
    · rw [show bytes a w = bytes a v from bytesReg,show bytes a v = bytes a u from bytesReg,
        show bytes a u = bytes a s from bytesReg]
      exact h.mem.move remaining
  have r3 := one_bltu e p3 (lhs := 5) (rhs := 22) (target := 872)
    (by decide +kernel) (payloadOpDecode3 w (e.controls _ p3.frame).2.2) 616 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) limit tag' rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 248) 248 s,observe (address l.actualEntry 250) 250 u,
      observe (address l.actualEntry 254) 254 v,observe (address l.actualEntry 256) 256 w] = payloadLog a.b := by
    rw [← e.located.entry];rfl
  have path := r0.path.append (r1.path.append (r2.path.append r3.1.path))
  change Path engine .linuxRV a.b [_,_,_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (payloadScope e)
  rw [number_nat,show (16 : Address).toNat = 16 by rfl] at run r3
  by_cases unknown : 16 < id.val
  · simp only [decide_eq_true_eq,if_pos unknown] at r3 run ⊢
    exact ⟨_,run,stage.jump r3.2,tag'.jump,len'.jump,(finish.regKeep (by decide)).jump⟩
  · simp only [decide_eq_true_eq,if_neg unknown] at r3 run ⊢
    exact ⟨_,run,stage.skip r3.2,tag'.skip,len'.skip,(finish.regKeep (by decide)).skip⟩

end Quic.TPRead.RISCV64
