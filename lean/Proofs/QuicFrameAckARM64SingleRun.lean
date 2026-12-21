import Proofs.QuicFrameAckARM64SpaceRun
import Proofs.QuicFrameAckARM64SingleGrant
namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Quic.TPRead (copy_size)
open Quic.TPRead.Registered (Before before_append before_cons before_nil before_flatMap before_site count)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open Quic.TPRead (Stores window)
open Quic.TPRead.Registered (count_eq readsImage)

open Quic.TPRead (scratch_width)
open Quic.TPRead.Registered (decodedStatus decodedMemory decoderStatus decoderMemory)

theorem SingleReady.log (h : SingleReady a s wire) :
    Quic.Vget.ARM64.expectedTrace (a.b.child .single) s = varintLog os.profile a.b wire := by
  have width := scratch_width h.data (show (Quic.Vget.ARM64.available s).toNat = (window wire).length by rw [h.size,count_eq])
  rw [Quic.Vget.ARM64.expectedTrace,Quic.Vget.ARM64.selectedWidth,h.input,width,h.capacity,h.output,h.size]
  rfl

theorem SingleReady.execute (h : SingleReady a s wire) (e : Loaded l a)
    (z : SingleGrant a) (rest : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b (decoderChildren a (spaceChildren a (singleChildren a rest)))
      [.nested .single (.inr (.inr (.inl (varintLog os.profile a.b wire))))] s t ∧
      (varintLog os.profile a.b wire).length ≤ 67 ∧
      t.pc = resume a.b .first ∧ Quic.Vget.ARM64.NormalReturn s t ∧
      t.mem = Quic.Vget.ARM64.referenceMemory s := by
  have cert := h.certify e z
  have entry := h.entry e z
  obtain ⟨t,fetch,mem,ret,bound,_⟩ := Quic.TPRead.ARM64.Decoder.run entry
  rw [h.log] at fetch bound
  have run : Quic.Vget.ARM64.Fetched (Quic.Vget.ARM64.program (a.b.child .single)) s (varintLog os.profile a.b wire) t := fetch
  have done : t.pc = resume a.b .first := ret.1.trans h.returning
  have before := beforeReturn e wire
  have jump : singleReturn a s t := by
    refine ⟨_,run,?_,ret.1⟩
    rw [h.returning]
    exact before
  have unique : ∀ u, singleReturn a s u → t = u := by
    rintro u ⟨log,steps,away,exit⟩
    rw [h.returning] at exit away
    exact firstUnique run steps before away done exit
  have witness : singleWitness a s t (varintLog os.profile a.b wire) := by
    have kind : (callSite (leafCall os.profile)).kind = .single := by cases os <;> rfl
    exact ⟨leafCall os.profile,kind,cert,(h.log).symm,fetch,ret,mem,bound⟩
  exact ⟨t,.call .single (Call.first.present os.profile) (congrArg some h.pc) jump witness unique,Nat.le_trans bound (by decide),done,ret,mem⟩

theorem SingleReady.result (h : SingleReady a s wire)
    (ret : Quic.Vget.ARM64.NormalReturn s t) (mem : t.mem = Quic.Vget.ARM64.referenceMemory s) :
    reg t 0 = decodedStatus wire ∧
    t.mem = decodedMemory wire s.mem (fun w v =>
      (s.mem.write64 (arg os.profile a.b 16) w).write64 (arg os.profile a.b 24) v) := by
  have addr : relativeAddress (arg os.profile a.b 16) 8 = arg os.profile a.b 24 := by
    unfold arg relativeAddress
    rw [BitVec.add_assoc];rfl
  constructor
  · change t.readReg64 (.gpr 0) = _
    rw [ret.2.2.2.1]
    rw [h.input,decoderStatus h.data h.size]
  · rw [mem,Quic.Vget.ARM64.referenceMemory,h.input,h.output,addr,decoderMemory h.data h.size]

end Quic.FrameAck.ARM64
