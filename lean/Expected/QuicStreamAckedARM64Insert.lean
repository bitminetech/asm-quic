import Expected.QuicStreamAckedARM64Entry
import Expected.QuicStreamAckedInsert
import Models.QuicRangesAddARM64

namespace Quic.StreamAcked.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

/-- The OS index here belongs to the caller. The proof identifies each
    specialization definitionally with the registered child model. -/
def insertModel (os : OS) : RangesAdd.Registered.Model os.profile where
  Entry := State
  State := State
  image := RangesAdd.ARM64.image
  layout := RangesAdd.ARM64.layout
  initial := id
  admitted := RangesAdd.ARM64.Admitted os.profile
  step := fun load s => RangesAdd.ARM64.transition load.actualEntry (RangesAdd.ARM64.layout load s).continuation
  before := fun s => RangesAdd.ARM64.memoryBytes s.mem
  after := fun _ s => RangesAdd.ARM64.memoryBytes s.mem
  complete := fun load s t => t.pc = (RangesAdd.ARM64.layout load s).continuation
  abi := fun load s t => t.pc = (RangesAdd.ARM64.layout load s).continuation ∧ t.sp = s.sp ∧
    t.status = .Running ∧ ∀ r : BitVec 5, 9 ≤ r.toNat → RangesAdd.ARM64.reg t r = RangesAdd.ARM64.reg s r
  status := fun s => RangesAdd.ARM64.reg s 0
  bound := 256

def insertCode {os : OS} (l : Load os.profile) : Region :=
  ⟨l.actualEntry,RangesAdd.ARM64.image.length⟩

structure InsertEnv {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  valid : ∀ b, (insertCode (d.load (addSite b))).Valid
  state : ∀ b, (buffers a).ram.Disjoint (insertCode (d.load (addSite b)))
  stack : ∀ b, ((buffers a).stackRead os.profile).Disjoint (insertCode (d.load (addSite b)))
  separate : ∀ b, ((buffers a).code os.profile).Disjoint (insertCode (d.load (addSite b)))
  child : ∀ b, RangesAdd.ARM64.HasImage (d.load (addSite b)).actualEntry a.initial.mem
  wrapper : readsImage a.initial.mem.read8 (buffers a).entry (image os.profile)

end Quic.StreamAcked.ARM64
