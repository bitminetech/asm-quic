import Expected.QuicTPReadGrants
import Expected.QuicTPReadARM64ABI
import Expected.QuicTPReadARM64Varint
import Expected.QuicTPReadARM64CID
import Expected.QuicTPReadARM64Copy

noncomputable section
namespace Quic.TPRead.ARM64
open Arm64
open Quic.Baseline (Region Equal Address)
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.TPRead.Registered
open Quic.Vget (relativeAddress)

variable {os : OS}


def ImageFrame (a : Invocation os) (s : Arm64.State) : Prop :=
  (∀ v, ¬ Writable os.profile a.b v → s.mem.read8 v = a.initial.mem.read8 v) ∧
  ∀ v, s.mem.perm v = a.initial.mem.perm v

structure DecoderImage (a : Invocation os) : Prop where
  code : (Region.mk (a.b.child .varint) Quic.Vget.ARM64.imageBytes.length).Valid
  apart : (a.b.stack os.profile).Disjoint ⟨a.b.child .varint,Quic.Vget.ARM64.imageBytes.length⟩
  image : ∀ s, ImageFrame a s → Quic.Vget.ARM64.HasImage (a.b.child .varint) s.mem

structure Comparison (a : Invocation os) : Prop where
  code : ∀ off ∈ [844,964,1052],
    ComparisonImage os.profile a.b (cidTail a.b) (a.b.entry + BitVec.ofNat 64 off)
  image : ∀ s, ImageFrame a s → Quic.CidIs.ARM64.HasImage (a.b.child .cid) Quic.CidIs.ARM64.jumpWord s.mem
  tail : ∀ s, ImageFrame a s → Quic.Equal.ARM64.HasImage (cidTail a.b) s.mem

structure Admitted (l : Load os.profile) (a : Invocation os) : Prop where
  loaded : Loaded l a
  decoder : DecoderImage a
  comparison : Comparison a

end Quic.TPRead.ARM64
