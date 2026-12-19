import Proofs.QuicTPReadRISCV64ZeroCID
import Proofs.QuicTPReadEraseCID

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
set_option maxHeartbeats 4000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}


open Quic.RISCV64.WordRAM


variable {yes : Bool}

def originalTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 608,fetchWidth (address b.entry 608) 608,[(.read,cell .linuxRV b 168,8)]⟩,
   ⟨address b.entry 610,fetchWidth (address b.entry 610) 610,[]⟩]

theorem originalTestScope (e : Loaded l a) : Scoped .linuxRV a.b (originalTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 608)
    (by change 608 + _ ≤ 1088;have := (fw 608).2;omega) (fw 608).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 168,8))
      (show reads .linuxRV a.b (cell .linuxRV a.b 168) 8 from
        .inr (.inr (g.frameRead (d := 168) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 610)
    (by change 610 + _ ≤ 1088;have := (fw 610).2;omega) (fw 610).1 noAccess) ?_
  exact .empty

def originalOKLog (b : Buffers) : List Event :=
  [⟨address b.entry 614,fetchWidth (address b.entry 614) 614,[]⟩]

theorem originalOKScope (e : Loaded l a) : Scoped .linuxRV a.b (originalOKLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 614)
    (by change 614 + _ ≤ 1088;have := (fw 614).2;omega) (fw 614).1 noAccess) ?_
  exact .empty

def initialTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 780,fetchWidth (address b.entry 780) 780,[(.read,cell .linuxRV b 168,8)]⟩,
   ⟨address b.entry 782,fetchWidth (address b.entry 782) 782,[]⟩]

theorem initialTestScope (e : Loaded l a) : Scoped .linuxRV a.b (initialTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 780)
    (by change 780 + _ ≤ 1088;have := (fw 780).2;omega) (fw 780).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 168,8))
      (show reads .linuxRV a.b (cell .linuxRV a.b 168) 8 from
        .inr (.inr (g.frameRead (d := 168) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 782)
    (by change 782 + _ ≤ 1088;have := (fw 782).2;omega) (fw 782).1 noAccess) ?_
  exact .empty

def initialOKLog (b : Buffers) : List Event :=
  [⟨address b.entry 786,fetchWidth (address b.entry 786) 786,[]⟩]

theorem initialOKScope (e : Loaded l a) : Scoped .linuxRV a.b (initialOKLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 786)
    (by change 786 + _ ≤ 1088;have := (fw 786).2;omega) (fw 786).1 noAccess) ?_
  exact .empty

def retryTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 868,fetchWidth (address b.entry 868) 868,[(.read,cell .linuxRV b 168,8)]⟩,
   ⟨address b.entry 870,fetchWidth (address b.entry 870) 870,[]⟩]

theorem retryTestScope (e : Loaded l a) : Scoped .linuxRV a.b (retryTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 868)
    (by change 868 + _ ≤ 1088;have := (fw 868).2;omega) (fw 868).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 168,8))
      (show reads .linuxRV a.b (cell .linuxRV a.b 168) 8 from
        .inr (.inr (g.frameRead (d := 168) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 870)
    (by change 870 + _ ≤ 1088;have := (fw 870).2;omega) (fw 870).1 noAccess) ?_
  exact .empty

def checkCIDLog (k : Identity) (yes : Bool) (b : Buffers) : List Event :=
  match k with
  | .original => originalTestLog b ++ if yes then originalOKLog b else []
  | .initial => initialTestLog b ++ if yes then initialOKLog b else []
  | .retry => retryTestLog b

private theorem changeLog {xs ys : List Event} (eq : xs = ys)
    (h : Path engine .linuxRV a.b xs s t) : Path engine .linuxRV a.b ys s t := eq ▸ h

theorem checkCID (k : Identity) (e : Loaded l a) (c : Children RAMMachine)
    (back : CIDBack l a s (cidOffset k+12) cur last wire q yes) :
    ∃ t, Route engine .linuxRV a.b c ((checkCIDLog k yes a.b).map Observation.step) s t ∧
      LoopAt l a t (if yes then 872 else 1054) cur wire q ∧
      HasWord t 24 last := by
  have h := back.loop
  let ptr := cell .linuxRV a.b 168
  have ok : canRead a.b ptr 8 := ⟨by decide,e.geometry.cellAligned (by decide) (by decide),
    .inr (.inr (e.geometry.frameRead (by decide) (by decide)))⟩
  obtain ⟨r,p⟩ := one_load8 e h.pc (src := 2) (dst := 10) (eraseOpSite4 k)
    (eraseOpDecode4 k s (e.controls _ h.pc.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.sp 168 rfl ptr rfl ok
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u := regStep l.actualEntry (cidOffset k+12) s 10 (mappedBytes (mapping a s) ptr 8)
  rw [show instructionWidth (cidOffset k+12) = 2 by cases k <;> rfl] at p
  have stage : LoopAt l a u (cidOffset k+14) cur wire q :=
    ⟨p,h.sp.regKeep (by decide),h.conn.regKeep (by decide),h.cursor.regKeep (by decide),
      h.stop.regKeep (by decide),h.seen.regKeep (by decide),h.mem⟩
  have val : HasWord u 10 (if yes then 1 else 0) := by
    have equal := (mappedWord (a := a) (s := s) (e.geometry.frameFit (d := 168) (by decide)) rfl).trans back.result
    rw [← equal]
    exact word_set (validReg _ (by decide)) _
  have stop : HasWord u 24 last := back.finish.regKeep (by decide)
  cases k with
  | original =>
    have branch := one_branch e stage.pc (lhs := 10) (rhs := 0) (target := 1054)
      (by decide +kernel) (clearOpDecode0 u (e.controls _ stage.pc.frame).2.2)
      .eq 444 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) val rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
    have log : [observe (address l.actualEntry 608) 608 s] ++
        [observe (address l.actualEntry 610) 610 u] = originalTestLog a.b := by
      rw [← e.located.entry]
      simp [observe,originalTestLog,cell,reg2 h.sp]
    have steps := r.path.append branch.1.path
    have path := changeLog (a := a) log steps
    have run := Route.block (c := c) path (originalTestScope e)
    cases yes
    · simp only [checkCIDLog,Bool.false_eq_true,if_false,List.append_nil]
      exact ⟨_,run,stage.jump branch.2,stop.jump⟩
    · let y := skipStep l.actualEntry 610 u
      have here : LoopAt l a y 614 cur wire q := stage.skip branch.2
      have next : HasWord y 24 last := stop.skip
      obtain ⟨jump,pc⟩ := one_jal e here.pc (dest := 872) (by decide +kernel)
        (clearOpDecode1 y (e.controls _ here.pc.frame).2.1) 258 rfl
        (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
      have move : [observe (address l.actualEntry 614) 614 y] = originalOKLog a.b := by
        rw [← e.located.entry];rfl
      rw [move] at jump
      simp only [checkCIDLog,if_true,List.map_append]
      exact ⟨_,run.append (.block jump.path (originalOKScope e)),here.jump pc,next.jump⟩
  | initial =>
    have branch := one_branch e stage.pc (lhs := 10) (rhs := 0) (target := 1054)
      (by decide +kernel) (clearOpDecode2 u (e.controls _ stage.pc.frame).2.2)
      .eq 272 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) val rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
    have log : [observe (address l.actualEntry 780) 780 s] ++
        [observe (address l.actualEntry 782) 782 u] = initialTestLog a.b := by
      rw [← e.located.entry]
      simp [observe,initialTestLog,cell,reg2 h.sp]
    have steps := r.path.append branch.1.path
    have path := changeLog (a := a) log steps
    have run := Route.block (c := c) path (initialTestScope e)
    cases yes
    · simp only [checkCIDLog,Bool.false_eq_true,if_false,List.append_nil]
      exact ⟨_,run,stage.jump branch.2,stop.jump⟩
    · let y := skipStep l.actualEntry 782 u
      have here : LoopAt l a y 786 cur wire q := stage.skip branch.2
      have next : HasWord y 24 last := stop.skip
      obtain ⟨jump,pc⟩ := one_jal e here.pc (dest := 872) (by decide +kernel)
        (clearOpDecode3 y (e.controls _ here.pc.frame).2.1) 86 rfl
        (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
      have move : [observe (address l.actualEntry 786) 786 y] = initialOKLog a.b := by
        rw [← e.located.entry];rfl
      rw [move] at jump
      simp only [checkCIDLog,if_true,List.map_append]
      exact ⟨_,run.append (.block jump.path (initialOKScope e)),here.jump pc,next.jump⟩
  | retry =>
    have branch := one_branch e stage.pc (lhs := 10) (rhs := 0) (target := 1054)
      (by decide +kernel) (clearOpDecode4 u (e.controls _ stage.pc.frame).2.1)
      .eq 184 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) val rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
    have log : [observe (address l.actualEntry 868) 868 s] ++
        [observe (address l.actualEntry 870) 870 u] = retryTestLog a.b := by
      rw [← e.located.entry]
      simp [observe,retryTestLog,cell,reg2 h.sp]
    have steps := r.path.append branch.1.path
    have path := changeLog (a := a) log steps
    have run := Route.block (c := c) path (retryTestScope e)
    cases yes
    · simp only [checkCIDLog,Bool.false_eq_true,if_false,List.append_nil]
      exact ⟨_,run,stage.jump branch.2,stop.jump⟩
    · exact ⟨_,run,stage.skip branch.2,stop.skip⟩

end Quic.TPRead.RISCV64
