import Expected.QuicStreamAckedX86Entry
import Expected.QuicStreamAckedInsert
import Models.QuicRangesAddX86_64

namespace Quic.StreamAcked.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

/-- The OS index here belongs to the caller. The proof identifies each
    specialization definitionally with the registered child model. -/
def insertModel (os : OS) : RangesAdd.Registered.Model os.profile where
  Entry := Cpu
  State := Cpu
  image := RangesAdd.X86_64.image
  layout := RangesAdd.X86_64.layout
  initial := id
  admitted := RangesAdd.X86_64.Admitted os.profile
  step := fun load s => RangesAdd.X86_64.transition load.actualEntry (RangesAdd.X86_64.layout load s).continuation
  before := fun s => RangesAdd.X86_64.memoryBytes s.mem
  after := fun _ s => RangesAdd.X86_64.memoryBytes s.mem
  complete := fun load s t => t.rip = (RangesAdd.X86_64.layout load s).continuation
  abi := fun load s t => t.rip = (RangesAdd.X86_64.layout load s).continuation ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.ms = none ∧ ∀ r, RangesAdd.X86_64.preserved r → t.regs.get r = s.regs.get r
  status := fun s => s.regs.rax
  bound := 256

def insertCode {os : OS} (l : Load os.profile) : Region :=
  ⟨l.actualEntry,RangesAdd.X86_64.image.length⟩

structure InsertEnv {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  valid : ∀ b, (insertCode (d.load (addSite b))).Valid
  state : ∀ b, (buffers a).ram.Disjoint (insertCode (d.load (addSite b)))
  stack : ∀ b, ((buffers a).stackRead os.profile).Disjoint (insertCode (d.load (addSite b)))
  separate : ∀ b, ((buffers a).code os.profile).Disjoint (insertCode (d.load (addSite b)))
  child : ∀ b, RangesAdd.X86_64.HasImage (d.load (addSite b)).actualEntry a.initial.mem
  executable : ∀ b v, (insertCode (d.load (addSite b))).Contains v →
    a.executable v ∧ canonical v = true

end Quic.StreamAcked.X86_64
