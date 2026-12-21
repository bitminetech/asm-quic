import Proofs.QuicFrameAckX86Issue
import Proofs.QuicFrameAckRecoveryLayout
import Expected.QuicOnAckX86AllCalls

noncomputable section
namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.TPRead.Registered (readsImage)


/-- Loader and platform resources for an incoming ACK call. Register,
    argument, cursor and incoming edge facts are established by the parser. -/
structure RecoveryAccess {os : OS} (a : Invocation os) where
  text : ∀ m : Mem, Immutable os.profile a.b m.read a.initial.mem.read → Text a m
  executable : ∀ v, Executable os.profile a.b v → a.executable v ∧ canonical v = true
  canonicalReturn : canonical a.b.ret = true
  readable : ∀ v, Readable os.profile a.b v → a.readable v ∧ canonical v = true
  writable : ∀ v, Writable os.profile a.b v → a.writable v ∧ canonical v = true
  code : Code a
  gone : GoneEnv a
  detect : DetectEnv a

end Quic.OnAck.X86_64

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

open Quic.HeapAlloc.Registered (offset_in inside_offset)
open Quic.StreamFree.Registered (submem)

structure RecoveryMap (a : Invocation os) where
  b : OnAck.Registered.Buffers
  layout : RecoveryLayout os.profile a.b b
  ret : b.ret = resume a.b .recover
  calls : OnAck.Registered.Calls os.profile
  nested : OnAck.Registered.Resolved (a.calls (recoverSite os.profile)) calls
  targets : ∀ i, b.child (OnAck.Registered.callSite i).kind = (calls i).actualEntry
  geometry : OnAck.Registered.Geometry os.profile b
  canon : canonical (a.b.child .recovery) = true

def RecoveryMap.invokeAt (z : RecoveryMap a) (s : Cpu) : Quic.OnAck.X86_64.Invocation os :=
  ⟨s,a.calls (recoverSite os.profile),z.calls,z.b,a.readable,a.writable,a.executable⟩

structure Recovery (a : Invocation os) extends RecoveryMap a where
  grant : ∀ s, Framed a s → Quic.OnAck.X86_64.RecoveryAccess (toRecoveryMap.invokeAt s)

variable {s : Cpu} {m : Bytes} {xs ys : Slots}

theorem recoveryLoaded (e : Loaded l a) (z : Recovery a)
    (h : Launched a m xs ys .recover s)
    (arena : s.regs.rdi = a.b.arena)
    (request : s.regs.rsi = cell os.profile a.b (ackAt os.profile))
    (ranges : s.regs.rdx = a.b.work+128) :
    Quic.OnAck.X86_64.Loaded (a.calls (recoverSite os.profile)) (z.invokeAt s) := by
  have layout := z.layout
  have g := e.geometry
  let env := z.grant s h.frame
  have entry : z.b.entry = (a.calls (recoverSite os.profile)).actualEntry :=
    layout.entry.trans (Call.recover.target e.located)
  have ret : z.b.ret = OnAck.Registered.continuation (a.calls (recoverSite os.profile)) :=
    z.ret.trans (resume_eq e .recover)
  refine ⟨rfl,z.nested,⟨entry,ret,z.targets⟩,z.geometry,?_,h.live,?_,?_,?_,?_,?_,h.direction,?_,
    env.text,env.executable,env.canonicalReturn,env.readable,
    env.writable⟩
  · exact h.pc.trans layout.entry.symm
  · exact h.sp.trans layout.sp.symm
  · change s.mem.readSize .q z.b.sp = z.b.ret
    rw [layout.sp,← h.sp,h.link,z.ret]
  · exact arena.trans layout.arena.symm
  · exact request.trans layout.request.symm
  · exact ranges.trans layout.addr.symm
  · apply recoveryBinding layout g e.incoming.1 e.located e.link
    · have text := (Framed.text e h.frame).wrapper
      cases os <;> exact text
    · intro v n hv i hi
      exact (e.executable _ (offset_in g.code hv hi)).1

end Quic.FrameAck.X86_64
