import Proofs.QuicRecordSentARM64TimerCall

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

theorem timer_stack_address (e : Loaded load a) {j : Nat} (hj : j < 80) :
    (a.b.scratch os.profile).Contains
      (a.b.childSP os.profile - 80 + BitVec.ofNat 64 j) ∧
      (a.b.childSP os.profile - 80 + BitVec.ofNat 64 j).toNat < (a.b.fp os.profile).toNat := by
  let st := timerStack os.profile a.b
  have valid : st.Valid := Nat.le_trans (timer_stack e.geometry).2.1.2 e.geometry.scratch
  have b : st.base = a.b.childSP os.profile - 80 := by cases os <;> rfl
  have size : st.size = 80 := by cases os <;> rfl
  rw [← b]
  exact timer_below e.geometry (offset_in valid (show inside st st.base st.size from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) (by rw [size];omega))

open Quic.SetLossTimer.RFC9002.Registered (codeRegions)
open Quic.SetLossTimer.RFC9002.ARM64 (spaceBase ptoBase)
open Quic.PTOPeriod (apart)

def TimerText (a : Invocation os) (base : Address) (len : Nat) :=
  ∀ i < len, ¬ Writable os.profile a.b (base + BitVec.ofNat 64 i)

theorem Loaded.safe (env : Loaded load a) {b : Address} {len n : Nat}
    (hit : Region.mk b len ∈ a.b.images os.profile) (fit : n ≤ len) : TimerText a b n := by
  have valid := env.geometry.executable hit
  intro i hi
  have mem := offset_in valid (show inside (Region.mk b len) b len from ⟨Nat.le_refl _,Nat.le_refl _⟩)
    (Nat.lt_of_lt_of_le hi fit)
  have ok := env.geometry.codeProtected ⟨_,hit,mem⟩
  exact fun bad => bad.elim ok.1 ok.2

theorem TimerText.stack {b : Address} {len : Nat} (w : TimerText a b len)
    (h : TimerReady a s) (e : Loaded load a) : apart b len (SetLossTimer.RFC9002.ARM64.frame s) 80 := by
  rw [h.frame_eq]
  intro i hi j hj eq
  exact w i hi (.inr (eq.symm ▸ (timer_stack_address e hj).1))

theorem TimerText.deadline {b : Address} {len : Nat} (w : TimerText a b len)
    (e : Loaded load a) : apart b len (a.b.conn a.x + SetLossTimer.lossTimerOffset) 8 := by
  have f := e.input.connField e.geometry (d := 2304) (by decide) (by decide)
  intro i hi j hj eq
  exact w i hi (.inl (eq.symm ▸ offset_in e.geometry.state (f.hit) hj))

def WordText (b : Address) (ws : List (BitVec 32)) (m : Memory) : Prop :=
  ∀ i : Fin ws.length, let v := b + BitVec.ofNat 64 (4 * i.val)
    v.toNat % 4 = 0 ∧ m.canExec v 4 = true ∧ m.read32 v = ws[i.val]

theorem TimerText.keep {b : Address} {ws : List (BitVec 32)}
    (w : TimerText a b (4 * ws.length)) (h : TimerReady a s)
    (im : WordText b ws a.initial.mem) : WordText b ws s.mem := by
  intro i
  obtain ⟨al,exe,rd⟩ := im i
  refine ⟨al,(h.held.frame.executable _ _).trans exe,?_⟩
  refine (h.held.frame.read32 _ ?_).trans rd
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact w _ (by omega)

theorem Loaded.timerPos (env : Loaded load a) : a.calls.timer.base = a.b.timer := by
  cases os <;> exact env.located.timer.symm

theorem Loaded.timer_text (env : Loaded load a) : TimerText a a.calls.timer.base (4 * SetLossTimer.RFC9002.ARM64.words.length) := by
  apply env.safe (len := (SetLossTimer.RFC9002.Registered.fetchImage (timerProfile os.profile)).length)
  · rw [env.timerPos]; simp [Buffers.images,Buffers.timerCode]
  · cases os <;> decide +kernel

theorem Loaded.timer_live (env : Loaded load a) (h : TimerReady a s) : SetLossTimer.RFC9002.ARM64.HasImage a.calls.timer.base s.mem :=
  TimerText.keep (ws := SetLossTimer.RFC9002.ARM64.words) env.timer_text h (by rw [env.timerPos]; exact (Framed.text env (Framed.start a)).timer)

theorem Loaded.spacePos (env : Loaded load a) : (SetLossTimer.RFC9002.ARM64.spaceBase a.calls.timer.base) = a.b.space := by
  cases os <;> exact (env.located.space.trans env.link.nested).symm

theorem Loaded.space_text (env : Loaded load a) : TimerText a (SetLossTimer.RFC9002.ARM64.spaceBase a.calls.timer.base) (4 * Space.ARM64.words.length) := by
  apply env.safe (len := 64)
  · rw [env.spacePos]; simp [Buffers.images,Buffers.spaceCode]
  · cases os <;> decide +kernel

theorem Loaded.space_live (env : Loaded load a) (h : TimerReady a s) : Space.ARM64.HasImage (SetLossTimer.RFC9002.ARM64.spaceBase a.calls.timer.base) s.mem :=
  TimerText.keep (ws := Space.ARM64.words) env.space_text h (by rw [env.spacePos]; exact (Framed.text env (Framed.start a)).space)

theorem Loaded.periodPos (env : Loaded load a) : (ptoBase a.calls.timer.base) = a.b.period := by
  cases os <;> exact env.located.period.symm

theorem Loaded.period_text (env : Loaded load a) : TimerText a (ptoBase a.calls.timer.base) (4 * PTOPeriodUncapped.ARM64.words.length) := by
  apply env.safe (len := 192)
  · rw [env.periodPos]; simp [Buffers.images,Buffers.periodCode]
  · cases os <;> decide +kernel

theorem Loaded.period_live (env : Loaded load a) (h : TimerReady a s) : PTOPeriodUncapped.ARM64.HasImage (ptoBase a.calls.timer.base) s.mem :=
  TimerText.keep (ws := PTOPeriodUncapped.ARM64.words) env.period_text h (by rw [env.periodPos]; exact (Framed.text env (Framed.start a)).period)

end Quic.RecordSent.ARM64
