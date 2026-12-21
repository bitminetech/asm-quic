import Proofs.QuicOnAckX86TimerAdmit
import Proofs.QuicOnAckTimerInputs
import Expected.QuicOnAckX86TimerEnv
import Expected.QuicOnAckX86TimerRun
import Proofs.QuicSetLossTimerRFCX86_64EntryScan
namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

open Quic.StreamFree.Registered (readsImage)
open Quic.OnLossTimer.Registered (timer_slot timer_slots publicSlots public_slot_bounds match_public)
open Quic.TPWrite.X86_64 (read_word)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {u : TimerPlacement a.calls}

theorem timer_stack_address (e : Loaded l a) {j : Nat} (hj : j < 64) :
    ((buffers a).scratch os.profile).Contains
      (childSP os.profile (buffers a) - 64 + BitVec.ofNat 64 j) ∧
      (childSP os.profile (buffers a) - 64 + BitVec.ofNat 64 j).toNat < ((buffers a).fp os.profile).toNat := by
  let st := timerStack os.profile (buffers a)
  have valid : st.Valid := Nat.le_trans (timer_stack e.geometry).2.1.2 e.geometry.scratch
  have b : st.base = childSP os.profile (buffers a) - 64 := by cases os <;> rfl
  have size : st.size = 72 := by cases os <;> rfl
  rw [← b]
  exact timer_below e.geometry (offset_in valid (show inside st st.base st.size from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) (by rw [size];omega))

open Quic.SetLossTimer.RFC9002.Registered (codeRegions)
open Quic.SetLossTimer.RFC9002.X86_64 (spaceBase ptoBase)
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
    (h : TimerStart a s) (e : Loaded l a) : apart b len (SetLossTimer.RFC9002.X86_64.timerStack s) 64 := by
  unfold SetLossTimer.RFC9002.X86_64.timerStack;rw [h.sp_eq]
  intro i hi j hj eq
  exact w i hi (.inr (eq.symm ▸ (timer_stack_address e hj).1))

theorem TimerText.deadline {b : Address} {len : Nat} (w : TimerText a b len)
    (e : Loaded l a) : apart b len (a.b.connection + SetLossTimer.lossTimerOffset) 8 := by
  intro i hi j hj eq
  exact w i hi (.inl (eq.symm ▸ offset_in e.geometry.state e.geometry.timerWord hj))

def ByteText (b : Address) (len : Nat) (m : Mem) :=
  (List.range len).map (fun j => UInt8.ofBitVec (m.read (b + BitVec.ofNat 64 j)))

theorem TimerText.keep {b : Address} {len : Nat} (w : TimerText a b len) (h : TimerStart a s) :
    ByteText b len s.mem = ByteText b len a.initial.mem := by
  apply List.map_congr_left
  intro j hj
  exact congrArg UInt8.ofBitVec (h.writes _ (w j (List.mem_range.mp hj)))

theorem TimerText.spills {b : Address} {len : Nat} (w : TimerText a b len) (h : TimerStart a s)
    (e : Loaded l a) :
    ByteText b len (SetLossTimer.RFC9002.X86_64.entrySpills s) = ByteText b len a.initial.mem := by
  refine Eq.trans ?_ (w.keep h)
  apply List.map_congr_left
  intro j hj
  exact congrArg UInt8.ofBitVec
    (SetLossTimer.RFC9002.X86_64.prologueFrame s b len (w.stack h e) j (List.mem_range.mp hj))

theorem TimerEnv.timer_text (env : TimerEnv a u) : TimerText a u.load.base SetLossTimer.RFC9002.X86_64.image.length := by
  apply env.safe (len := (SetLossTimer.RFC9002.Registered.fetchImage (timerProfile os.profile)).length)
  · cases os <;> exact .head _
  · cases os <;> decide +kernel

theorem TimerEnv.timer_live (env : TimerEnv a u) (h : TimerStart a s) :
    SetLossTimer.RFC9002.X86_64.memoryImage u.load.base s.mem = SetLossTimer.RFC9002.X86_64.image :=
  ((env.timer_text).keep h).trans env.timer

theorem TimerEnv.timer_spilled (env : TimerEnv a u) (h : TimerStart a s) (e : Loaded l a) :
    SetLossTimer.RFC9002.X86_64.memoryImage u.load.base (SetLossTimer.RFC9002.X86_64.entrySpills s) = SetLossTimer.RFC9002.X86_64.image :=
  ((env.timer_text).spills h e).trans env.timer

theorem TimerEnv.space_text (env : TimerEnv a u) : TimerText a (spaceBase u.load.base) 22 := by
  apply env.safe (len := 64)
  · cases os <;> exact  .tail _ (.head _)
  · cases os <;> decide +kernel

theorem TimerEnv.space_live (env : TimerEnv a u) (h : TimerStart a s) :
    Space.X86_64.memoryImage (spaceBase u.load.base) s.mem = Space.Registered.image .linuxX86 :=
  ((env.space_text).keep h).trans env.space

theorem TimerEnv.space_spilled (env : TimerEnv a u) (h : TimerStart a s) (e : Loaded l a) :
    Space.X86_64.memoryImage (spaceBase u.load.base) (SetLossTimer.RFC9002.X86_64.entrySpills s) = Space.Registered.image .linuxX86 :=
  ((env.space_text).spills h e).trans env.space

theorem TimerEnv.period_text (env : TimerEnv a u) : TimerText a (ptoBase u.load.base) PTOPeriodUncapped.X86_64.byteImage.length := by
  apply env.safe (len := 192)
  · cases os <;> exact  .tail _ (.tail _ (.head _))
  · cases os <;> decide +kernel

theorem TimerEnv.period_live (env : TimerEnv a u) (h : TimerStart a s) :
    PTOPeriodUncapped.X86_64.memoryImage (ptoBase u.load.base) s.mem = PTOPeriodUncapped.X86_64.byteImage :=
  ((env.period_text).keep h).trans env.period

theorem TimerEnv.period_spilled (env : TimerEnv a u) (h : TimerStart a s) (e : Loaded l a) :
    PTOPeriodUncapped.X86_64.memoryImage (ptoBase u.load.base) (SetLossTimer.RFC9002.X86_64.entrySpills s) = PTOPeriodUncapped.X86_64.byteImage :=
  ((env.period_text).spills h e).trans env.period


end Quic.OnAck.X86_64
