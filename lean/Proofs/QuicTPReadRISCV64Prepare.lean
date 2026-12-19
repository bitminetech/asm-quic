import Proofs.QuicTPReadRISCV64PrepareSites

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
set_option maxHeartbeats 550000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}

def passSite (k : Identity) := cidByteOffset k + 16

def prepLog (k : Identity) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (prepareSite k + 0),fetchWidth (address b.entry (prepareSite k + 0)) (prepareSite k + 0),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (prepareSite k + 2),fetchWidth (address b.entry (prepareSite k + 2)) (prepareSite k + 2),[]⟩]

theorem prepScope (k : Identity) (e : Loaded l a) : Scoped .linuxRV a.b (prepLog k a.b) := by
  have g := e.geometry
  have top : prepareSite k ≤ 818 := by cases k <;> decide
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := prepareSite k + 0)
    (by change prepareSite k + 0 + _ ≤ 1088;have := (fw (prepareSite k + 0)).2;omega)
    (fw (prepareSite k + 0)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := prepareSite k + 2)
    (by change prepareSite k + 2 + _ ≤ 1088;have := (fw (prepareSite k + 2)).2;omega)
    (fw (prepareSite k + 2)).1 noAccess) ?_
  exact Scoped.empty

def prepMoveLog (k : Identity) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (prepareSite k + 6),fetchWidth (address b.entry (prepareSite k + 6)) (prepareSite k + 6),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (prepareSite k + 8),fetchWidth (address b.entry (prepareSite k + 8)) (prepareSite k + 8),[]⟩]

theorem prepMoveScope (k : Identity) (e : Loaded l a) : Scoped .linuxRV a.b (prepMoveLog k a.b) := by
  have g := e.geometry
  have top : prepareSite k ≤ 818 := by cases k <;> decide
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := prepareSite k + 6)
    (by change prepareSite k + 6 + _ ≤ 1088;have := (fw (prepareSite k + 6)).2;omega)
    (fw (prepareSite k + 6)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := prepareSite k + 8)
    (by change prepareSite k + 8 + _ ≤ 1088;have := (fw (prepareSite k + 8)).2;omega)
    (fw (prepareSite k + 8)).1 noAccess) ?_
  exact Scoped.empty

def prepareLog (k : Identity) (b : Buffers) (n : Nat) :=
  prepLog k b ++ if n = 0 then [] else prepMoveLog k b

theorem prepMove (e : Loaded l a) (c : Children RAMMachine) {w : RAMMachine}
    (start : LoopAt l a w (prepareSite k+6) cur wire q)
    (slot : HasWord w 10 (a.b.slot .linuxRV)) (len : HasWord w 23 (BitVec.ofNat 64 v.length))
    (finish : HasWord w 24 last) :
    ∃ t, Route engine .linuxRV a.b c ((prepMoveLog k a.b).map Observation.step) w t ∧
      LoopAt l a t (cidByteOffset k) cur wire q ∧ HasWord t 23 (BitVec.ofNat 64 v.length) ∧
      HasWord t 24 last ∧ HasWord t 10 (a.b.slot .linuxRV) ∧ HasWord t 5 cur ∧ HasWord t 6 (a.b.slot .linuxRV) := by
  obtain ⟨r2,p3⟩ := one_add e start.pc (lhs := 0) (rhs := 19) (dst := 5) (prepOpSite2 k)
    (prepOpDecode2 k w (e.controls _ start.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 cur rfl start.cursor rfl
  rw [show (0 : Address) + cur = cur by simp] at r2 p3
  let y := regStep l.actualEntry (prepareSite k+6) w 5 cur
  rw [show instructionWidth (prepareSite k+6) = 2 by cases k <;> rfl] at p3
  change At (a := a) l y (prepareSite k+8) at p3
  have src : HasWord y 5 cur := word_set (validReg _ (by decide)) _
  have ptr : HasWord y 10 (a.b.slot .linuxRV) := slot.regKeep (by decide)
  obtain ⟨r3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 10) (dst := 6) (prepOpSite3 k)
    (prepOpDecode3 k y (e.controls _ p3.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl ptr rfl
  rw [show (0 : Address) + a.b.slot .linuxRV = a.b.slot .linuxRV by simp] at r3 p4
  let t := regStep l.actualEntry (prepareSite k+8) y 6 (a.b.slot .linuxRV)
  have target : prepareSite k+8 + instructionWidth (prepareSite k+8) = cidByteOffset k := by cases k <;> rfl
  rw [target] at p4
  have move := r2.path.append r3.path
  have moves : [observe (address l.actualEntry (prepareSite k+6)) (prepareSite k+6) w] ++
      [observe (address l.actualEntry (prepareSite k+8)) (prepareSite k+8) y] = prepMoveLog k a.b := by
    rw [prepMoveLog,e.located.entry];cases k <;> rfl
  rw [moves] at move
  refine ⟨t,.block move (prepMoveScope k e),⟨p4,?_,?_,?_,?_,?_,start.mem⟩,
    ?_,?_,ptr.regKeep (by decide),src.regKeep (by decide),word_set (validReg _ (by decide)) _⟩
  all_goals iterate 2 apply HasWord.regKeep _ (by decide)
  · exact start.sp
  · exact start.conn
  · exact start.cursor
  · exact start.stop
  · exact start.seen
  · exact len
  · exact finish

theorem prepareCID (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s (prepareSite k) cur wire q) (small : v.length ≤ 20)
    (len : HasWord s 23 (BitVec.ofNat 64 v.length))
    (finish : HasWord s 24 last) :
    ∃ t, Route engine .linuxRV a.b c ((prepareLog k a.b v.length).map Observation.step) s t ∧
      LoopAt l a t (if v.length = 0 then passSite k else cidByteOffset k) cur wire q ∧
      HasWord t 23 (BitVec.ofNat 64 v.length) ∧
      HasWord t 24 last ∧
      HasWord t 10 (a.b.slot .linuxRV) ∧
      (v ≠ [] → HasWord t 5 cur ∧ HasWord t 6 (a.b.slot .linuxRV)) := by
  have zero : BitVec.ofNat 64 v.length = 0 ↔ v.length = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  obtain ⟨r0,p1⟩ := one_addi e h.pc (src := 2) (dst := 10) (prepOpSite0 k)
    (prepOpDecode0 k s (e.controls _ h.pc.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.sp 112 rfl
  rw [show a.b.fp .linuxRV + sign_extend (m := 64) (112 : BitVec 12) = a.b.slot .linuxRV from rfl] at r0 p1
  let u := regStep l.actualEntry (prepareSite k) s 10 (a.b.slot .linuxRV)
  rw [show instructionWidth (prepareSite k) = 2 by cases k <;> rfl] at p1
  have stage : LoopAt l a u (prepareSite k+2) cur wire q :=
    ⟨p1,h.sp.regKeep (by decide),h.conn.regKeep (by decide),h.cursor.regKeep (by decide),
      h.stop.regKeep (by decide),h.seen.regKeep (by decide),h.mem⟩
  have slot : HasWord u 10 (a.b.slot .linuxRV) := word_set (validReg _ (by decide)) _
  have size : HasWord u 23 (BitVec.ofNat 64 v.length) := len.regKeep (by decide)
  have next : HasWord u 24 last := finish.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_branch e stage.pc (lhs := 23) (rhs := 0) (target := passSite k)
    (prepOpSite1 k) (prepOpDecode1 k u (e.controls _ stage.pc.frame).2.2) .eq 24 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) size rfl rfl
    (by cases k <;> unfold address <;> rw [BitVec.add_assoc] <;> rfl) (by cases k <;> decide)
  have path := r0.path.append r1.path
  have log : [observe (address l.actualEntry (prepareSite k)) (prepareSite k) s] ++
      [observe (address l.actualEntry (prepareSite k+2)) (prepareSite k+2) u] = prepLog k a.b := by
    rw [prepLog,e.located.entry];cases k <;> rfl
  rw [log] at path
  have run := Route.block (c := c) path (prepScope k e)
  have wd : instructionWidth (prepareSite k+2) = 4 := by cases k <;> rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,zero,wd] at p2 run
  by_cases empty : v.length = 0
  · simp only [if_pos empty] at run p2 ⊢
    rw [prepareLog,if_pos empty,List.append_nil]
    exact ⟨_,run,stage.jump p2,size.jump,next.jump,slot.jump,
      fun bad => False.elim (bad (List.length_eq_zero_iff.mp empty))⟩
  simp only [if_neg empty] at run p2 ⊢
  let w := skipStep l.actualEntry (prepareSite k+2) u
  have start : LoopAt l a w (prepareSite k+6) cur wire q := stage.skip p2
  obtain ⟨t,path',done,count,fin,ptr,regs⟩ := prepMove (v := v) e c start slot.skip size.skip next.skip
  rw [prepareLog,if_neg empty,List.map_append]
  exact ⟨t,run.append path',done,count,fin,ptr,fun _ => regs⟩

end Quic.TPRead.RISCV64
