import Proofs.QuicCrxCompactX86CompactRun
import Proofs.QuicCrxCompactPositive

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline Quic.Reference.CrxCompact
open Quic.Put24.Contract (Load Event)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

theorem bodyCodeFits {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (i w : Nat) (bound : i + w ≤ 333) (pos : 0 < w) :
    FitsLive (codeLoan (linkedImage os.profile) (key l s))
      ⟨.fetch, offset l.actualEntry i, w⟩ := by
  let k := key l s
  let im := linkedImage os.profile
  have h := entry.2.1.readValid (codeLoan im k) (by simp [reads, im, k, machine])
  have size : (codeLoan im k).size = 333 := by cases os <;> rfl
  exact offsetFits (codeLoan im k) h i w (size ▸ bound) pos .fetch

def BodySafe (os : OS) (l : Load os.profile) (s : State) (o : Observation) : Prop :=
  Safe os.profile (linkedImage os.profile) s.cpu.mem.read (key l s) o ∧ 1 < o.fetch.width

theorem idleBody {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (i w : Nat) (bound : i + w ≤ 333) (pos : 1 < w) :
    BodySafe os l s (idle l.actualEntry i w) :=
  ⟨⟨rfl, bodyCodeFits entry i w bound (by omega), by simp [idle]⟩, pos⟩

private abbrev ReadRegions {os : OS} (l : Load os.profile) (s : State) (e : Event) :=
  FitsLive (header (key l s)) e ∨ FitsLive (active s.cpu.mem.read (key l s)) e ∨
  FitsLive (source s.cpu.mem.read (key l s)) e ∨ FitsLive (stackLoan os.profile (key l s)) e

private abbrev WriteRegions {os : OS} (l : Load os.profile) (s : State) (e : Event) :=
  FitsLive (header (key l s)) e ∨ FitsLive (active s.cpu.mem.read (key l s)) e ∨
  FitsLive (destination s.cpu.mem.read (key l s)) e

theorem readBody {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (i w : Nat) (bound : i + w ≤ 333) (pos : 1 < w)
    (p : Word) (n : Nat) (data : ReadRegions l s ⟨.read, p, n⟩) :
    BodySafe os l s (readAt l.actualEntry i w p n) := by
  refine ⟨⟨rfl, bodyCodeFits entry i w bound (by omega), ?_⟩, pos⟩
  intro e eMem
  simp only [readAt, List.mem_singleton] at eMem
  subst e
  exact data

def Writing (s : State) : Prop := status (inputState s) = 0 ∧ (inputState s).taken ≠ 0

theorem writeBody {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (i w : Nat) (bound : i + w ≤ 333) (pos : 1 < w)
    (p : Word) (n : Nat) (permission : Writing s) (data : WriteRegions l s ⟨.write, p, n⟩) :
    BodySafe os l s (writeAt l.actualEntry i w p n) := by
  refine ⟨⟨rfl, bodyCodeFits entry i w bound (by omega), ?_⟩, pos⟩
  intro e eMem
  simp only [writeAt, List.mem_singleton] at eMem
  subst e
  exact ⟨permission.1, permission.2, data⟩

theorem readWriteBody {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (i w : Nat) (bound : i + w ≤ 333) (pos : 1 < w)
    (p : Word) (n : Nat) (permission : Writing s)
    (reading : ReadRegions l s ⟨.read, p, n⟩) (writing : WriteRegions l s ⟨.write, p, n⟩) :
    BodySafe os l s (readWriteAt l.actualEntry i w p n) := by
  refine ⟨⟨rfl, bodyCodeFits entry i w bound (by omega), ?_⟩, pos⟩
  intro e eMem
  simp [readWriteAt] at eMem
  rcases eMem with rfl | rfl
  · exact reading
  · exact ⟨permission.1, permission.2, writing⟩

theorem fixedHeaderFits {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (i : Nat) (bound : i + 8 ≤ 24)
    (touch : Quic.Put24.Contract.Access) :
    FitsLive (header (key l s)) ⟨touch, offset (key l s).space (baseOffset+i), 8⟩ := by
  rw [← offsetAdd]
  exact offsetFits (header _) (headerValid entry.2.1) i 8 bound (by decide) touch

theorem slotFits {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (count : inputCount s ≤ 4)
    (i j : Nat) (hi : i < inputCount s) (hj : j+8 ≤ 16)
    (touch : Quic.Put24.Contract.Access) :
    FitsLive (active s.cpu.mem.read (key l s)) ⟨touch, offset (slotAt (key l s).space i) j, 8⟩ := by
  let k := key l s
  let r := active s.cpu.mem.read k
  have ac : activeCount s.cpu.mem.read k = inputCount s := if_pos count
  have size : r.size = 16 * inputCount s := by change 16 * activeCount _ _ = _; rw [ac]
  have valid : r.Valid := by
    change (offset k.space rangesOffset).toNat + r.size ≤ 2^64
    have sv : k.space.toNat + spaceSize ≤ 2^64 := entry.2.1.spaceValid
    rw [size, offsetNat k.space rangesOffset (by unfold rangesOffset spaceSize at *; omega)]
    unfold rangesOffset spaceSize at *
    omega
  have fits := offsetFits r valid (16*i+j) 8 (by rw [size]; omega) (by decide) touch
  simpa only [r, active, slotAt, offsetAdd, Nat.add_assoc] using fits

def BodyTrace (os : OS) (l : Load os.profile) (s : State) (trace : List Observation) : Prop :=
  ∀ o ∈ trace, BodySafe os l s o

theorem bodyAppend {os : OS} {l : Load os.profile} {s : State} {a b : List Observation} :
    BodyTrace os l s (a ++ b) ↔ BodyTrace os l s a ∧ BodyTrace os l s b := by
  unfold BodyTrace
  constructor
  · intro h
    exact ⟨fun o mem => h o (List.mem_append_left _ mem), fun o mem => h o (List.mem_append_right _ mem)⟩
  · rintro ⟨h, g⟩ o mem
    exact (List.mem_append.mp mem).elim (h o) (g o)

local macro "body_idle " h:ident : tactic =>
  `(tactic| exact idleBody $h _ _ (by decide) (by decide))

local macro "body_read " h:ident " using " proof:term : tactic =>
  `(tactic| exact readBody $h _ _ (by decide) (by decide) _ _ $proof)

local macro "body_write " h:ident " with " permission:ident " using " proof:term : tactic =>
  `(tactic| exact writeBody $h _ _ (by decide) (by decide) _ _ $permission $proof)

local macro "body_rmw " h:ident " with " permission:ident " using " read:term ", " write:term : tactic =>
  `(tactic| exact readWriteBody $h _ _ (by decide) (by decide) _ _ $permission $read $write)

theorem headBody {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) : BodyTrace os l s (headTrace (key l s)) := by
  intro o mem
  simp [headTrace] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · body_read entry using (.inl (headerCountFits entry.2.1))
  · body_idle entry
  · body_idle entry
  · body_read entry using (.inl (fixedHeaderFits entry 0 (by decide) .read))
  · body_read entry using (.inl (fixedHeaderFits entry 8 (by decide) .read))

private theorem scanPlanBody {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (small : inputCount s ≤ 4)
    (n i : Nat) (bound : i+n < inputCount s) (prev : Word) :
    BodyTrace os l s (scanPlan l.actualEntry s.cpu.mem.read n (slotAt (key l s).space i) prev).trace := by
  induction n generalizing i prev with
  | zero =>
    intro o mem
    simp [scanPlan, scanLoopTrace] at mem
    rcases mem with rfl | rfl <;> body_idle entry
  | succ n ih =>
    rw [scanPlan, ← slotSucc]
    let next := slotAt (key l s).space (i+1)
    let lo := word s.cpu.mem.read next
    let hi := word s.cpu.mem.read (offset next 8)
    have before : i+1 < inputCount s := by omega
    have leftFit : FitsLive (active s.cpu.mem.read (key l s)) ⟨.read, next, 8⟩ := by
      simpa only [offsetZero] using slotFits entry small (i+1) 0 before (by decide) .read
    have rightFit : FitsLive (active s.cpu.mem.read (key l s)) ⟨.read, offset next 8, 8⟩ :=
      slotFits entry small (i+1) 8 before (by decide) .read
    have baseCase : ∀ q r,
        BodyTrace os l s (scanLoopTrace l.actualEntry ++ scanNextTrace l.actualEntry next q r) := by
      intro q r
      cases q <;> cases r <;>
        intro o mem <;>
        simp [scanLoopTrace, scanNextTrace] at mem <;>
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | body_idle entry
        | body_read entry using (.inr (.inl leftFit))
        | body_read entry using (.inr (.inl rightFit))
    change BodyTrace os l s (if decide (prev.toNat < lo.toNat) && decide (lo.toNat < hi.toNat)
      then ⟨_, _, _⟩ else ⟨_, _, _⟩ : ScanResult).trace
    split
    · exact bodyAppend.mpr ⟨baseCase _ _, ih (i+1) (by omega) hi⟩
    · exact baseCase _ _

private theorem scanBody {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (count : inputCount s ≤ 4) :
    BodyTrace os l s (scanTrace l.actualEntry (key l s).space (inputTaken s) s.cpu.mem.read (inputCount s)) := by
  unfold scanTrace
  apply bodyAppend.mpr
  constructor
  · intro o mem
    simp [scanStartTrace] at mem
    rcases mem with rfl | rfl | rfl <;> body_idle entry
  · split
    · simp [BodyTrace]
    · rename_i nz
      apply bodyAppend.mpr
      constructor
      · intro o mem
        simp [rangeHeadTrace] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl
        · body_idle entry
        · body_read entry using (.inr (.inl (by simpa only [offsetZero] using slotFits entry count 0 0 (by omega) (by decide) .read)))
        · body_read entry using (.inr (.inl (slotFits entry count 0 8 (by omega) (by decide) .read)))
        · body_idle entry
        · body_idle entry
      · split
        · apply bodyAppend.mpr
          constructor
          · unfold firstGuardTrace
            split <;> (try split) <;>
              (intro o mem
               simp at mem
               rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> body_idle entry)
          · split
            · intro o mem
              rcases List.mem_cons.mp mem with rfl | h
              · body_idle entry
              · exact scanPlanBody entry count (inputCount s-1) 0 (by omega) _ o h
            · simp [BodyTrace]
        · simp [BodyTrace]

private theorem tailBody {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (origin take last : Word) :
    BodyTrace os l s (tailTrace l.actualEntry origin take last) := by
  unfold tailTrace absoluteTrace
  split <;> (repeat' split) <;>
    (intro o mem
     simp at mem
     rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> body_idle entry)

theorem validationBody {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (count : inputCount s ≤ 4) :
    BodyTrace os l s (validationTrace l s) := by
  unfold validationTrace
  dsimp only
  refine bodyAppend.mpr ⟨bodyAppend.mpr ⟨headBody entry, scanBody entry count⟩, ?_⟩
  split
  · simp [BodyTrace]
  · exact tailBody entry _ _ _

theorem movedExact {os : OS} {l : Load os.profile} {s : State} (writing : Writing s) :
    moved s.cpu.mem.read (key l s) = endOf (inputState s).ranges - (inputState s).taken :=
  if_pos writing

private theorem payloadBody {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (writing : Writing s)
    (length : Nat) (movedLen : moved s.cpu.mem.read (key l s) = length)
    (room : (inputTaken s).toNat + length ≤ capacity) (i n : Nat) (bound : i+n ≤ length) :
    BodyTrace os l s (copyTrace l.actualEntry (offset (key l s).block (inputTaken s).toNat)
      (key l s).block i n) := by
  let k := key l s
  have b := entry.2.1.blockValid
  change k.block.toNat + capacity ≤ 2^64 at b
  have takenPos : 0 < (inputTaken s).toNat := Nat.pos_of_ne_zero writing.2
  have dst : (destination s.cpu.mem.read k).Valid := by
    change k.block.toNat + moved s.cpu.mem.read k ≤ 2^64
    rw [movedLen]
    omega
  induction n generalizing i with
  | zero =>
    intro o mem
    simp [copyTrace] at mem
    rcases mem with rfl | rfl <;> body_idle entry
  | succ n ih =>
    unfold copyTrace
    apply bodyAppend.mpr
    refine ⟨?_, ih (i+1) (by omega)⟩
    have src : (source s.cpu.mem.read k).Valid := by
      change (offset k.block (inputTaken s).toNat).toNat + moved s.cpu.mem.read k ≤ 2^64
      rw [movedLen, offsetNat _ _ (by unfold capacity at *; omega)]
      omega
    have rs := offsetFits (source s.cpu.mem.read k) src i 1
      (by change i+1 ≤ moved s.cpu.mem.read k; rw [movedLen]; omega) (by decide) .read
    have wd := offsetFits (destination s.cpu.mem.read k) dst i 1
      (by change i+1 ≤ moved s.cpu.mem.read k; rw [movedLen]; omega) (by decide) .write
    intro o mem
    simp [copyIteration] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · body_idle entry
    · body_idle entry
    · body_read entry using (.inr (.inr (.inl rs)))
    · body_write entry with writing using (.inr (.inr wd))
    · body_idle entry
    · body_idle entry

private theorem shiftRestBody {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (writing : Writing s) (small : inputCount s ≤ 4)
    (i n : Nat) (bound : i+n < inputCount s) :
    BodyTrace os l s (shiftRestTrace l.actualEntry (key l s).space n i) := by
  have dec : BodyTrace os l s (shiftDecTrace l.actualEntry) := by
    intro o mem
    simp [shiftDecTrace] at mem
    rcases mem with rfl | rfl <;> body_idle entry
  induction n generalizing i with
  | zero => exact dec
  | succ n ih =>
    unfold shiftRestTrace
    refine bodyAppend.mpr ⟨bodyAppend.mpr ⟨dec, ?_⟩, ih (i+1) (by omega)⟩
    have next := show i+1 < inputCount s by omega
    have rdLo := slotFits entry small (i+1) 0 next (by decide) .read
    have rdHi := slotFits entry small (i+1) 8 next (by decide) .read
    have wrLo := slotFits entry small (i+1) 0 next (by decide) .write
    have wrHi := slotFits entry small (i+1) 8 next (by decide) .write
    rw [offsetZero] at rdLo wrLo
    intro o mem
    simp [shiftNextTrace] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · body_idle entry
    · body_rmw entry with writing using (.inr (.inl rdLo)), (.inr (.inl wrLo))
    · body_rmw entry with writing using (.inr (.inl rdHi)), (.inr (.inl wrHi))
    · body_idle entry

private theorem slideRestBody {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (writing : Writing s) (small : inputCount s ≤ 4)
    (i n : Nat) (bound : i+n < inputCount s) :
    BodyTrace os l s (slideRestTrace l.actualEntry (key l s).space n i) := by
  have test : BodyTrace os l s (slideTestTrace l.actualEntry) := by
    intro o mem
    simp [slideTestTrace] at mem
    rcases mem with rfl | rfl <;> body_idle entry
  induction n generalizing i with
  | zero => exact test
  | succ n ih =>
    unfold slideRestTrace
    refine bodyAppend.mpr ⟨bodyAppend.mpr ⟨test, ?_⟩, ih (i+1) (by omega)⟩
    have rdLo := slotFits entry small (i+1) 0 (by omega) (by decide) .read
    have rdHi := slotFits entry small (i+1) 8 (by omega) (by decide) .read
    have wrLo := slotFits entry small i 0 (by omega) (by decide) .write
    have wrHi := slotFits entry small i 8 (by omega) (by decide) .write
    rw [offsetZero] at rdLo wrLo
    intro o mem
    simp [slideStepTrace] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · body_read entry using (.inr (.inl rdLo))
    · body_read entry using (.inr (.inl rdHi))
    · body_write entry with writing using (.inr (.inl wrLo))
    · body_write entry with writing using (.inr (.inl wrHi))
    all_goals body_idle entry

private theorem rewriteBody {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (writing : Writing s) (small : inputCount s ≤ 4)
    (n : Nat) (bound : n < inputCount s) (m : Bytes) :
    BodyTrace os l s (rewriteTrace l.actualEntry (key l s).space (inputTaken s) n m) := by
  unfold rewriteTrace
  apply bodyAppend.mpr
  constructor
  · apply bodyAppend.mpr
    refine ⟨bodyAppend.mpr ⟨?_, shiftRestBody entry writing small 0 n (by omega)⟩, ?_⟩
    · have wrLo := slotFits entry small 0 0 (by omega) (by decide) .write
      have wrHi := slotFits entry small 0 8 (by omega) (by decide) .write
      have rdHi := slotFits entry small 0 8 (by omega) (by decide) .read
      rw [offsetZero] at wrLo
      intro o mem
      simp [shiftHeadTrace] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · body_idle entry
      · body_idle entry
      · body_write entry with writing using (.inr (.inl wrLo))
      · body_rmw entry with writing using (.inr (.inl rdHi)), (.inr (.inl wrHi))
    · intro o mem
      simp [retireTestTrace] at mem
      rcases mem with rfl | rfl
      · body_read entry using (.inr (.inl (slotFits entry small 0 8 (by omega) (by decide) .read)))
      · body_idle entry
  · split
    · refine bodyAppend.mpr ⟨?_, slideRestBody entry writing small 0 n (by omega)⟩
      intro o mem
      simp [retireCountTrace] at mem
      rcases mem with rfl | rfl | rfl
      · body_idle entry
      · body_write entry with writing using (.inl (fixedHeaderFits entry 16 (by decide) .write))
      · body_idle entry
    · simp [BodyTrace]

theorem compactBody {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (writing : Writing s) (small : inputCount s ≤ 4)
    (n : Nat) (bound : n < inputCount s) (length : Nat)
    (movedLen : moved s.cpu.mem.read (key l s) = length)
    (room : (inputTaken s).toNat+length ≤ capacity) :
    BodyTrace os l s (compactTrace (key l s) s.cpu.mem.read (inputOrigin s) (inputTaken s) n length) := by
  unfold compactTrace
  apply bodyAppend.mpr
  refine ⟨bodyAppend.mpr ⟨bodyAppend.mpr ⟨?_, ?_⟩,
    payloadBody entry writing length movedLen room 0 length (by omega)⟩, rewriteBody entry writing small n bound _⟩
  · intro o mem
    simp [publishTrace] at mem
    rcases mem with rfl | rfl | rfl
    · body_idle entry
    · body_write entry with writing using (.inl (fixedHeaderFits entry 0 (by decide) .write))
    · body_write entry with writing using (.inl (fixedHeaderFits entry 8 (by decide) .write))
  · intro o mem
    simp [prepTrace] at mem
    rcases mem with rfl | rfl | rfl <;> body_idle entry

end Quic.CrxCompact.X86_64
