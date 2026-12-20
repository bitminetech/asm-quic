import Expected.QuicTPReadGrants
import Expected.QuicTPReadX86ABI
import Expected.QuicTPReadX86Varint
import Expected.QuicTPReadX86CID
import Expected.QuicTPReadX86Copy

noncomputable section
namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline (Region Equal Address)
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.TPRead.Registered
open Quic.Vget (relativeAddress)

variable {os : OS}


def ImageFrame (a : Invocation os) (s : Cpu) : Prop :=
  ∀ v, ¬ Writable os.profile a.b v → s.mem.read v = a.initial.mem.read v

structure DecoderImage (a : Invocation os) : Prop where
  code : (Region.mk (a.b.child .varint) Quic.Vget.X86_64.bytes.length).Valid
  apart : (a.b.stack os.profile).Disjoint ⟨a.b.child .varint,Quic.Vget.X86_64.bytes.length⟩
  canonicalCode : ∀ i < Quic.Vget.X86_64.bytes.length,
    canonical (relativeAddress (a.b.child .varint) i) = true
  image : ∀ s, ImageFrame a s →
    Quic.Vget.X86_64.memoryImage (a.b.child .varint) s.mem = Quic.Vget.X86_64.bytes

structure Comparison (a : Invocation os) : Prop where
  code : ∀ off ∈ [960,1165,1260],
    ComparisonImage os.profile a.b (cidTail a.b) (a.b.entry + BitVec.ofNat 64 off)
  image : ∀ s, ImageFrame a s → Quic.CidIs.X86_64.HasImage (a.b.child .cid) s.mem
  tail : ∀ s, ImageFrame a s → Quic.Equal.X86_64.HasImage (cidTail a.b) s.mem
  entry : canonical (a.b.child .cid) = true
  mismatch : canonical (Quic.Equal.address (a.b.child .cid) 29) = true
  target : canonical (cidTail a.b) = true
  loop : canonical (Quic.Equal.address (cidTail a.b) 9) = true
  exit : canonical (Quic.Equal.address (cidTail a.b) 38) = true

structure TokenImage (a : Invocation os) : Prop where
  code : CopyCode os.profile a.b (a.b.entry + 1039)
  image : ∀ s, ImageFrame a s → Quic.Copy.X86_64.HasImage (a.b.child .copy) s.mem
  target : canonical (a.b.child .copy) = true

structure Admitted (l : Load os.profile) (a : Invocation os) : Prop where
  loaded : Loaded l a
  decoder : DecoderImage a
  comparison : Comparison a
  token : TokenImage a

end Quic.TPRead.X86_64
