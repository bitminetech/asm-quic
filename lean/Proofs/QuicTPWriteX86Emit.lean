import Proofs.QuicTPWriteEmission
import Proofs.QuicTPWriteX86Enter

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

theorem Loaded.resumeAddress (e : Loaded l a) (k : Fin 6) :
    continuation (a.calls k) = a.b.entry + BitVec.ofNat 64 (resumeOffset k) := by
  have offsets : ∀ j : Fin 6, callOffset os.profile j + os.profile.callLength = resumeOffset j := by
    cases os <;> decide +kernel
  rw [continuation,e.bound.call,BitVec.add_assoc,← BitVec.ofNat_add,offsets]

theorem emitScope (e : Loaded l a) (k : Fin 6) (h : Reload os.profile a.b (bytes s.mem) key v off)
    (fit : off + (TPInt.encode key v).length ≤ 88) :
    Scoped os.profile a.b (emitLog os.profile a.b k off (TPInt.encode key v).length) := by
  unfold emitLog
  refine Scoped.append ?_ (copyScope e _ h.wire fit)
  unfold enterLog
  have g := e.geometry
  have bound : resumeOffset k ≤ 492 := by
    rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have span : (a.b.code os.profile).size = 620 := by cases os <;> rfl
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess h.cursor.scope)) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess h.count.scope)) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  exact Scoped.empty

def emittedTrace (p : Profile) (b : Buffers) (k : Fin 6) (off n : Nat) (log : CallLog) :
    List (Observation CallLog) :=
  .nested .integer log :: (emitLog p b k off n).map Observation.step

theorem emittedCost (b : Buffers) (k : Fin 6) (off n : Nat) (log : CallLog) :
    cost charge (emittedTrace os.profile b k off n log) = charge log + (7 + 1 * n) := by
  rw [emittedTrace,costInvoke,emitLog,List.length_append,copyLength]
  have len : (enterLog os.profile b k).length = 6 := rfl
  omega

theorem Prepared.emit (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a)
    (saved : wordAt (bytes s.mem) (field os.profile a.b 24) = dest a.b off)
    (fit : off + (TPInt.encode key v).length ≤ 88) :
    ∃ t u log, Route engine os.profile a.b (children a)
        (emittedTrace os.profile a.b k off (TPInt.encode key v).length log) s u ∧
      Reports a k key v log ∧ Back a k key v s t ∧
      Copied a (integerIndex k) (field os.profile a.b 40) (TPInt.encode key v) off t u ∧
      packet a.b (bytes s.mem) (bytes u.mem) off (TPInt.encode key v) := by
  obtain ⟨t,log,route,report,back⟩ := h.invoke e z
  have reload := back.result.reload e.geometry saved
  have pc : At a t (resumeOffset k + 0) := by
    exact ⟨back.pc.trans (e.resumeAddress k),back.live,back.framed⟩
  have df : t.flags.df = false := (congrArg Prod.fst back.ambient).trans h.df
  obtain ⟨u,path,d⟩ := enter e reload pc back.sp back.zero df fit
  exact ⟨t,u,log,route.append (.block path (emitScope e k reload fit)),report,back,d,
    back.result.emitted e.geometry d.data.done⟩

end Quic.TPWrite.X86_64
