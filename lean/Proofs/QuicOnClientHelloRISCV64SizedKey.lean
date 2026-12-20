import Proofs.QuicOnClientHelloRISCV64Retry

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

def keyChoiceLog (b : Buffers) : List Event :=
  [⟨address b.entry 1344,fetchWidth (address b.entry 1344) 1344,[]⟩,
   ⟨address b.entry 1348,fetchWidth (address b.entry 1348) 1348,[]⟩,
   ⟨address b.entry 1350,fetchWidth (address b.entry 1350) 1350,[]⟩]

theorem keyChoiceScope (e : Loaded l a) : Scoped .linuxRV a.b (keyChoiceLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1344)
    (by change 1344 + _ ≤ 1482;have := (fw 1344).2;omega) (fw 1344).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1348)
    (by change 1348 + _ ≤ 1482;have := (fw 1348).2;omega) (fw 1348).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1350)
    (by change 1350 + _ ≤ 1482;have := (fw 1350).2;omega) (fw 1350).1 noAccess) ?_
  exact .empty

def keyShortLog (b : Buffers) : List Event :=
  [⟨address b.entry 1354,fetchWidth (address b.entry 1354) 1354,[]⟩]

theorem keyShortScope (e : Loaded l a) : Scoped .linuxRV a.b (keyShortLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1354)
    (by change 1354 + _ ≤ 1482;have := (fw 1354).2;omega) (fw 1354).1 noAccess) ?_
  exact .empty

def keyLengthLog (b : Buffers) (key : Share) :=
  keyChoiceLog b ++ if key.group = 29 then keyShortLog b else []

theorem keyLengthRun (e : Loaded l a) (c : Children RAMMachine) {key : Share}
    (h : FlagsAt l a s 1344 q mark) (someKey : q.share = some key)
    (shape : (key.group = 29 ∧ key.count = 32) ∨ (key.group = 23 ∧ key.count = 65)) :
    ∃ t, Route engine .linuxRV a.b c ((keyLengthLog a.b key).map Observation.step) s t ∧
      ScanAt l a t 1358 q mark ∧ HasWord t 23 (BitVec.ofNat 64 key.count) := by
  have g := h.scan
  have p0 := g.exit.pc
  obtain ⟨r0,p1⟩ := one_reg e p0 (n := 23) (by decide +kernel)
    (inst1344 s (e.controls _ p0.frame).2.2) (validReg _ (by decide)) 65
    (.inl (by simp [xreg,duringCall])) rfl
  let u := regStep l.actualEntry 1344 s 23 65
  change At (a := a) l u 1348 at p1
  have gu : ScanAt l a u 1348 q mark := g.afterReg p1 (by decide)
  have large : HasWord u 23 65 := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_reg e p1 (n := 5) (by decide +kernel)
    (inst1348 u (e.controls _ p1.frame).2.1) (validReg _ (by decide)) 29
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let v := regStep l.actualEntry 1348 u 5 29
  change At (a := a) l v 1350 at p2
  have gv : ScanAt l a v 1350 q mark := gu.afterReg p2 (by decide)
  have ref : HasWord v 5 29 := word_set (validReg _ (by decide)) _
  have len : HasWord v 23 65 := large.regKeep (by decide)
  have grp : HasWord v 24 (BitVec.ofNat 64 key.group) := by
    have := gv.group
    rw [chosenGroup,someKey] at this
    exact this
  have cmp := one_branch e p2 (lhs := 24) (rhs := 5) (target := 1358)
    (by decide +kernel) (inst1350 v (e.controls _ p2.frame).2.2) .ne 8 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) grp ref rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1344) 1344 s,observe (address l.actualEntry 1348) 1348 u,
      observe (address l.actualEntry 1350) 1350 v] = keyChoiceLog a.b := by
    rw [keyChoiceLog,e.located.entry];rfl
  have path := r0.path.append (r1.path.append cmp.1.path)
  change Path engine .linuxRV a.b [_,_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (keyChoiceScope e)
  rw [keyLengthLog,List.map_append]
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at cmp run
  rcases shape with ⟨tag,count⟩|⟨tag,count⟩
  · simp only [tag,if_neg (show ¬ BitVec.ofNat 64 29 ≠ 29 from by decide)] at cmp run
    have ready : ScanAt l a (skipStep l.actualEntry 1350 v) 1354 q mark := gv.skip cmp.2
    let w := skipStep l.actualEntry 1350 v
    have p3 := ready.exit.pc
    obtain ⟨r3,p4⟩ := one_reg e p3 (n := 23) (by decide +kernel)
      (inst1354 w (e.controls _ p3.frame).2.2) (validReg _ (by decide)) 32
      (.inl (by simp [xreg,duringCall])) rfl
    let t := regStep l.actualEntry 1354 w 23 32
    change At (a := a) l t 1358 at p4
    have finish : Path engine .linuxRV a.b (keyShortLog a.b) w t := by
      rw [keyShortLog,e.located.entry];exact r3.path
    rw [if_pos tag,count]
    exact ⟨_,run.append (.block finish (keyShortScope e)),ready.afterReg p4 (by decide),
      word_set (validReg _ (by decide)) _⟩
  · simp only [tag,if_pos (show BitVec.ofNat 64 23 ≠ 29 from by decide)] at cmp run
    rw [if_neg (by omega),List.map_nil,List.append_nil,count]
    exact ⟨_,run,gv.jump cmp.2,len.jump⟩

end Quic.OnClientHello.RISCV64
