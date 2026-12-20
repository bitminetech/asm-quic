import Expected.QuicOnClientHelloARM64OctetDecoder

noncomputable section
namespace Quic.OnClientHello.ARM64.Octet
open Arm64
open Quic.Baseline (Region Equal Address)
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.OnClientHello.Registered
open Quic.Rd8 (relativeAddress)

variable {os : OS}


def ImageFrame (a : Invocation os) (s : Arm64.State) : Prop :=
  (∀ v, ¬ Writable os.profile a.b v → s.mem.read8 v = a.initial.mem.read8 v) ∧
  ∀ v, s.mem.perm v = a.initial.mem.perm v

structure DecoderImage (a : Invocation os) : Prop where
  code : (Region.mk (a.b.child .rd8) Quic.Rd8.ARM64.imageBytes.length).Valid
  apart : (a.b.stack os.profile).Disjoint ⟨a.b.child .rd8,Quic.Rd8.ARM64.imageBytes.length⟩
  image : ∀ s, ImageFrame a s → Quic.Rd8.ARM64.HasImage (a.b.child .rd8) s.mem

end Quic.OnClientHello.ARM64.Octet
