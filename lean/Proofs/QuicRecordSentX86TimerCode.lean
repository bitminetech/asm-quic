import Proofs.QuicRecordSentX86TimerCall

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

theorem timer_stack_address (e : Loaded load a) {j : Nat} (hj : j < 64) :
    (a.b.scratch os.profile).Contains
      (a.b.childSP os.profile - 64 + BitVec.ofNat 64 j) ∧
      (a.b.childSP os.profile - 64 + BitVec.ofNat 64 j).toNat < (a.b.fp os.profile).toNat := by
  let st := timerStack os.profile a.b
  have valid : st.Valid := Nat.le_trans (timer_stack e.geometry).2.1.2 e.geometry.scratch
  have b : st.base = a.b.childSP os.profile - 64 := by cases os <;> rfl
  have size : st.size = 72 := by cases os <;> rfl
  rw [← b]
  exact timer_below e.geometry (offset_in valid (show inside st st.base st.size from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) (by rw [size];omega))

open Quic.SetLossTimer.RFC9002.Registered (codeRegions)
open Quic.SetLossTimer.RFC9002.X86_64 (spaceBase ptoBase)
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
    (h : TimerReady a s) (e : Loaded load a) : apart b len (SetLossTimer.RFC9002.X86_64.timerStack s) 64 := by
  unfold SetLossTimer.RFC9002.X86_64.timerStack;rw [h.sp_eq]
  intro i hi j hj eq
  exact w i hi (.inr (eq.symm ▸ (timer_stack_address e hj).1))

theorem TimerText.deadline {b : Address} {len : Nat} (w : TimerText a b len)
    (e : Loaded load a) : apart b len (a.b.conn a.x + SetLossTimer.lossTimerOffset) 8 := by
  have f := e.input.connField e.geometry (d := 2304) (by decide) (by decide)
  intro i hi j hj eq
  exact w i hi (.inl (eq.symm ▸ offset_in e.geometry.state (f.hit) hj))

def ByteText (b : Address) (len : Nat) (m : Mem) :=
  (List.range len).map (fun j => UInt8.ofBitVec (m.read (b + BitVec.ofNat 64 j)))

theorem TimerText.keep {b : Address} {len : Nat} (w : TimerText a b len) (h : TimerReady a s) :
    ByteText b len s.mem = ByteText b len a.initial.mem := by
  apply List.map_congr_left
  intro j hj
  exact congrArg UInt8.ofBitVec (h.held.frame _ (w j (List.mem_range.mp hj)))

theorem TimerText.spills {b : Address} {len : Nat} (w : TimerText a b len) (h : TimerReady a s)
    (e : Loaded load a) :
    ByteText b len (SetLossTimer.RFC9002.X86_64.entrySpills s) = ByteText b len a.initial.mem := by
  refine Eq.trans ?_ (w.keep h)
  apply List.map_congr_left
  intro j hj
  exact congrArg UInt8.ofBitVec
    (SetLossTimer.RFC9002.X86_64.prologueFrame s b len (w.stack h e) j (List.mem_range.mp hj))

theorem Loaded.timerPos (env : Loaded load a) : a.calls.timer.base = a.b.timer := by
  cases os <;> exact env.located.timer.symm

theorem Loaded.timer_text (env : Loaded load a) : TimerText a a.calls.timer.base SetLossTimer.RFC9002.X86_64.image.length := by
  apply env.safe (len := (SetLossTimer.RFC9002.Registered.fetchImage (timerProfile os.profile)).length)
  · rw [env.timerPos]; simp [Buffers.images,Buffers.timerCode]
  · cases os <;> decide +kernel

theorem Loaded.timer_live (env : Loaded load a) (h : TimerReady a s) :
    SetLossTimer.RFC9002.X86_64.memoryImage a.calls.timer.base s.mem = SetLossTimer.RFC9002.X86_64.image :=
  ((env.timer_text).keep h).trans (by rw [env.timerPos]; exact (Framed.text env (Framed.start a)).timer)

theorem Loaded.timer_spilled (env : Loaded load a) (h : TimerReady a s) (e : Loaded load a) :
    SetLossTimer.RFC9002.X86_64.memoryImage a.calls.timer.base (SetLossTimer.RFC9002.X86_64.entrySpills s) = SetLossTimer.RFC9002.X86_64.image :=
  ((env.timer_text).spills h e).trans (by rw [env.timerPos]; exact (Framed.text env (Framed.start a)).timer)

theorem Loaded.spacePos (env : Loaded load a) : (SetLossTimer.RFC9002.X86_64.spaceBase a.calls.timer.base) = a.b.space := by
  cases os <;> exact (env.located.space.trans env.link.nested).symm

theorem Loaded.space_text (env : Loaded load a) : TimerText a (SetLossTimer.RFC9002.X86_64.spaceBase a.calls.timer.base) 22 := by
  apply env.safe (len := 64)
  · rw [env.spacePos]; simp [Buffers.images,Buffers.spaceCode]
  · cases os <;> decide +kernel

theorem Loaded.space_live (env : Loaded load a) (h : TimerReady a s) :
    Space.X86_64.memoryImage (SetLossTimer.RFC9002.X86_64.spaceBase a.calls.timer.base) s.mem = Space.Registered.image .linuxX86 :=
  ((env.space_text).keep h).trans (by rw [env.spacePos]; exact (Framed.text env (Framed.start a)).space)

theorem Loaded.space_spilled (env : Loaded load a) (h : TimerReady a s) (e : Loaded load a) :
    Space.X86_64.memoryImage (SetLossTimer.RFC9002.X86_64.spaceBase a.calls.timer.base) (SetLossTimer.RFC9002.X86_64.entrySpills s) = Space.Registered.image .linuxX86 :=
  ((env.space_text).spills h e).trans (by rw [env.spacePos]; exact (Framed.text env (Framed.start a)).space)

theorem Loaded.periodPos (env : Loaded load a) : (ptoBase a.calls.timer.base) = a.b.period := by
  cases os <;> exact env.located.period.symm

theorem Loaded.period_text (env : Loaded load a) : TimerText a (ptoBase a.calls.timer.base) PTOPeriodUncapped.X86_64.byteImage.length := by
  apply env.safe (len := 192)
  · rw [env.periodPos]; simp [Buffers.images,Buffers.periodCode]
  · cases os <;> decide +kernel

theorem Loaded.period_live (env : Loaded load a) (h : TimerReady a s) :
    PTOPeriodUncapped.X86_64.memoryImage (ptoBase a.calls.timer.base) s.mem = PTOPeriodUncapped.X86_64.byteImage :=
  ((env.period_text).keep h).trans (by rw [env.periodPos]; exact (Framed.text env (Framed.start a)).period)

theorem Loaded.period_spilled (env : Loaded load a) (h : TimerReady a s) (e : Loaded load a) :
    PTOPeriodUncapped.X86_64.memoryImage (ptoBase a.calls.timer.base) (SetLossTimer.RFC9002.X86_64.entrySpills s) = PTOPeriodUncapped.X86_64.byteImage :=
  ((env.period_text).spills h e).trans (by rw [env.periodPos]; exact (Framed.text env (Framed.start a)).period)

end Quic.RecordSent.X86_64
