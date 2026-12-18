import Proofs.QuicCertExtsBorrow
import Proofs.QuicCertExtsX86Init
namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



theorem descRead (e : Loaded load a) {i : Nat} {x : Input}
    (w : Window a.b (original a) i x) (bank : Bank a (bytes s.mem))
    (args : Arguments os.profile a.b (bytes s.mem) i x.size) :
    s.mem.readSize .q (a.b.slot os.profile 8) = BitVec.ofNat 64 i ∧
    (s.mem.readSize .q (a.b.stage os.profile)).toNat = x.data.toList.length ∧
    DerNext.slice s.mem.read (a.b.base + BitVec.ofNat 64 i)
      x.data.toList.length = x.data.toList := by
  have g := e.geometry
  have fit := subvalid g.stack (g.slotInside (off := 8) (n := 8) (by decide) (by decide)).2
  have span := subvalid g.stack g.countInside

  refine ⟨(read_word _ _ fit).trans args.offset,?_,?_⟩
  · rw [read_word _ _ span,args.size,descSize w.within,Array.length_toList]
    rfl
  · apply w.slice g bank.view
    intro v
    simp [bytes,Quic.HeapFree.X86_64.bytes,v.isLt]

end Quic.CertExts.X86_64
