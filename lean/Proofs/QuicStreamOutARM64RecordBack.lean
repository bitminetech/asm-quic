import Proofs.QuicStreamOutARM64RecordRun
namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {m : Bytes} {c : Control} {count : UInt64} {t : Arm64.State}

variable {n : Nat}

def afterRecord (c : Control) := callOffset (recordCall c) + 4

theorem BeforeRecord.back (pre : BeforeRecord a m n c s) (e : Loaded l a) (z : RecordImage a)
    (data : RecordData a.b m count) :
    let u := invoke a.b (recordCall c) s
    ∀ t, StreamRef.ARM64.Run (a.b.child .record) u t →
    AtRecord a m c u → Active a t (afterRecord c) n := by
  intro u t run h
  have act := pre.active
  have g := e.geometry
  have grant := h.granted e z data
  obtain ⟨_,frame⟩ := h.effect e z data run
  have abi : StreamRef.ARM64.returned := (recordVerified os).callingConvention.2
  obtain ⟨pc,ambient,regs⟩ := abi _ _ _ grant run
  have f : Framed a t := by
    apply h.frame.extend
    rw [run.memory grant,StreamRef.ARM64.afterCount,StreamRef.ARM64.afterHigh,StreamRef.ARM64.afterLow,
      h.location e data,show StreamRef.ARM64.packet u = a.b.packet from h.packet]
    have cell {v : Address} (area : inside a.b.record v 8) (m : Arm64.Memory) (w : Address) :
        Quic.StreamAdvance.ARM64.MemoryFrame (Writable os.profile a.b) m (m.write64 v w) :=
      Quic.StreamAdvance.ARM64.MemoryFrame.word _ _ _ (fun _ hi => .inr (.inl (offset_in g.record area hi)))
    have gate := data.space
    exact ((cell (g.slotLow gate) _ _).trans (cell (g.slotHigh gate) _ _)).trans (cell g.usedRange _ _)
  have sp : t.sp = a.b.fp os.profile := by
    have eq := congrArg Arm64.State.sp ambient
    change t.sp = u.sp at eq
    rw [eq,h.sp,childSP,show os.profile.stack = 0 by cases os <;> rfl];simp
  have live : t.status = .Running := (congrArg Arm64.State.status ambient).trans h.live
  have vec : t.vregs = a.initial.vregs := (congrArg Arm64.State.vregs ambient).trans act.vectors
  refine ⟨f,pc.trans h.link,sp,?_,?_,?_,?_,?_,?_,?_,?_,?_,live,vec,?_⟩
  · exact (regs 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.arena
  · exact (regs 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.packet
  · exact (regs 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.stream
  · exact (regs 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.connection
  · exact (regs 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.cursor
  · exact (regs 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.limit
  · exact (regs 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.slot
  · exact (regs 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.report
  · exact (regs 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.space
  · exact (regs 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.platform

end Quic.StreamOut.ARM64
