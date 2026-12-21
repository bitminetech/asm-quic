import Proofs.QuicOnAckARM64TimerAdmit
import Proofs.QuicOnAckTimerInputs
import Expected.QuicOnAckARM64TimerEnv
import Expected.QuicOnAckARM64TimerRun

namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

open Quic.StreamFree.Registered (readsImage)
open Quic.OnLossTimer.Registered (timer_slot timer_slots publicSlots public_slot_bounds match_public)
open Quic.TPWrite.ARM64 (read_word)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Arm64.State}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {u : TimerPlacement a.calls}

theorem timer_stack_address (e : Loaded l a) {j : Nat} (hj : j < 80) :
    ((buffers a).scratch os.profile).Contains
      (childSP os.profile (buffers a) - 80 + BitVec.ofNat 64 j) ∧
      (childSP os.profile (buffers a) - 80 + BitVec.ofNat 64 j).toNat < ((buffers a).fp os.profile).toNat := by
  let st := timerStack os.profile (buffers a)
  have valid : st.Valid := Nat.le_trans (timer_stack e.geometry).2.1.2 e.geometry.scratch
  have b : st.base = childSP os.profile (buffers a) - 80 := by cases os <;> rfl
  have size : st.size = 80 := by cases os <;> rfl
  rw [← b]
  exact timer_below e.geometry (offset_in valid (show inside st st.base st.size from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) (by rw [size];omega))

open Quic.SetLossTimer.RFC9002.Registered (codeRegions)
open Quic.SetLossTimer.RFC9002.ARM64 (spaceBase ptoBase)
open Quic.PTOPeriod (apart)

def TimerText (a : Invocation os) (base : Address) (len : Nat) :=
  ∀ i < len, ¬ Writable os.profile (buffers a) (base + BitVec.ofNat 64 i)

theorem TimerEnv.safe (env : TimerEnv a u) {b : Address} {len n : Nat}
    (hit : Region.mk b len ∈ codeRegions u.load) (fit : n ≤ len) : TimerText a b n := by
  obtain ⟨valid,ram,stack⟩ := env.image.areas _ hit
  intro i hi
  have mem := offset_in valid (show inside (Region.mk b len) b len from ⟨Nat.le_refl _,Nat.le_refl _⟩)
    (Nat.lt_of_lt_of_le hi fit)
  exact fun bad => bad.elim (ram _ mem) (stack _ mem)

theorem TimerText.stack {b : Address} {len : Nat} (w : TimerText a b len)
    (h : TimerStart a s) (e : Loaded l a) : apart b len (SetLossTimer.RFC9002.ARM64.frame s) 80 := by
  rw [h.frame_eq]
  intro i hi j hj eq
  exact w i hi (.inr (eq.symm ▸ (timer_stack_address e hj).1))

theorem TimerText.deadline {b : Address} {len : Nat} (w : TimerText a b len)
    (e : Loaded l a) : apart b len (a.b.connection + SetLossTimer.lossTimerOffset) 8 := by
  intro i hi j hj eq
  exact w i hi (.inl (eq.symm ▸ offset_in e.geometry.state e.geometry.timerWord hj))

def WordText (b : Address) (ws : List (BitVec 32)) (m : Memory) : Prop :=
  ∀ i : Fin ws.length, let v := b + BitVec.ofNat 64 (4 * i.val)
    v.toNat % 4 = 0 ∧ m.canExec v 4 = true ∧ m.read32 v = ws[i.val]

theorem TimerText.keep {b : Address} {ws : List (BitVec 32)}
    (w : TimerText a b (4 * ws.length)) (h : TimerStart a s)
    (im : WordText b ws a.initial.mem) : WordText b ws s.mem := by
  intro i
  obtain ⟨al,exe,rd⟩ := im i
  refine ⟨al,(MemoryFrame.executable h.writes _ _).trans exe,?_⟩
  refine (MemoryFrame.read32 h.writes _ ?_).trans rd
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


end Quic.OnAck.ARM64
