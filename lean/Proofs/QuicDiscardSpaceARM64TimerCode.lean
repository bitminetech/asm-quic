import Expected.QuicDiscardSpaceARM64TimerEnv
import Proofs.QuicDiscardSpaceARM64TimerFinish
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 1900000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {u : TimerPlacement d}

open Quic.SetLossTimer.RFC9002.Registered (codeRegions)
open Quic.SetLossTimer.RFC9002.ARM64 (spaceBase ptoBase)
open Quic.PTOPeriod (apart)

def TimerText (a : Invocation os) (base : Address) (len : Nat) :=
  ∀ i < len, ¬ mutable os.profile (buffers a) (base + BitVec.ofNat 64 i)

theorem TimerEnv.safe (env : TimerEnv a u) {b : Address} {len n : Nat}
    (hit : Region.mk b len ∈ codeRegions u.load) (fit : n ≤ len) : TimerText a b n := by
  obtain ⟨valid,ram,stack⟩ := env.image.areas _ hit
  intro i hi
  have mem := offset_in valid (show inside (Region.mk b len) b len from ⟨Nat.le_refl _,Nat.le_refl _⟩)
    (Nat.lt_of_lt_of_le hi fit)
  exact fun bad => bad.elim (ram _ mem) (fun st => stack _ mem (stack_in st))

theorem TimerText.stack {b : Address} {len : Nat} (w : TimerText a b len)
    (h : TimerStart a s) (e : Loaded l a) : apart b len (SetLossTimer.RFC9002.ARM64.frame s) 80 := by
  rw [h.frame_eq]
  intro i hi j hj eq
  exact w i hi (.inr (eq.symm ▸ (timer_stack_address e hj).1))

theorem TimerText.deadline {b : Address} {len : Nat} (w : TimerText a b len)
    (e : Loaded l a) : apart b len (connection a + SetLossTimer.lossTimerOffset) 8 := by
  have f := a.input.connField 2304 (by decide) (by decide)
  intro i hi j hj eq
  exact w i hi (.inl (eq.symm ▸ offset_in e.geometry.stateValid (f.area e.geometry) hj))

def WordText (b : Address) (ws : List (BitVec 32)) (m : Memory) : Prop :=
  ∀ i : Fin ws.length, let v := b + BitVec.ofNat 64 (4 * i.val)
    v.toNat % 4 = 0 ∧ m.canExec v 4 = true ∧ m.read32 v = ws[i.val]

theorem TimerText.keep {b : Address} {ws : List (BitVec 32)}
    (w : TimerText a b (4 * ws.length)) (h : TimerStart a s)
    (im : WordText b ws a.initial.mem) : WordText b ws s.mem := by
  intro i
  obtain ⟨al,exe,rd⟩ := im i
  refine ⟨al,(h.writes.executable _ _).trans exe,?_⟩
  refine (h.writes.read32 _ ?_).trans rd
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact w _ (by omega)

theorem TimerEnv.timer_text (env : TimerEnv a u) : TimerText a u.load.base (4 * SetLossTimer.RFC9002.ARM64.words.length) := by
  apply env.safe (len := (SetLossTimer.RFC9002.Registered.fetchImage (timerProfile os.profile)).length)
  · cases os <;> exact .head _
  · cases os <;> decide +kernel

theorem TimerEnv.timer_live (env : TimerEnv a u) (h : TimerStart a s) : SetLossTimer.RFC9002.ARM64.HasImage u.load.base s.mem :=
  TimerText.keep (ws := SetLossTimer.RFC9002.ARM64.words) env.timer_text h env.timer

theorem TimerEnv.space_text (env : TimerEnv a u) : TimerText a (spaceBase u.load.base) (4 * Space.ARM64.words.length) := by
  apply env.safe (len := 64)
  · cases os <;> exact  .tail _ (.head _)
  · cases os <;> decide +kernel

theorem TimerEnv.space_live (env : TimerEnv a u) (h : TimerStart a s) : Space.ARM64.HasImage (spaceBase u.load.base) s.mem :=
  TimerText.keep (ws := Space.ARM64.words) env.space_text h env.space

theorem TimerEnv.period_text (env : TimerEnv a u) : TimerText a (ptoBase u.load.base) (4 * PTOPeriodUncapped.ARM64.words.length) := by
  apply env.safe (len := 192)
  · cases os <;> exact  .tail _ (.tail _ (.head _))
  · cases os <;> decide +kernel

theorem TimerEnv.period_live (env : TimerEnv a u) (h : TimerStart a s) : PTOPeriodUncapped.ARM64.HasImage (ptoBase u.load.base) s.mem :=
  TimerText.keep (ws := PTOPeriodUncapped.ARM64.words) env.period_text h env.period

end Quic.DiscardSpace.Machine.ARM64
