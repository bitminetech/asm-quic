import Expected.QuicOnClientHelloX86OctetDecoder

noncomputable section
namespace Quic.OnClientHello.X86_64.Octet
open X86
open Quic.Baseline (Region Equal Address)
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.OnClientHello.Registered
open Quic.Rd8 (relativeAddress)

variable {os : OS}


def ImageFrame (a : Invocation os) (s : Cpu) : Prop :=
  ∀ v, ¬ Writable os.profile a.b v → s.mem.read v = a.initial.mem.read v

structure DecoderImage (a : Invocation os) : Prop where
  code : (Region.mk (a.b.child .rd8) Quic.Rd8.X86_64.bytes.length).Valid
  apart : (a.b.stack os.profile).Disjoint ⟨a.b.child .rd8,Quic.Rd8.X86_64.bytes.length⟩
  canonicalCode : ∀ i < Quic.Rd8.X86_64.bytes.length,
    canonical (relativeAddress (a.b.child .rd8) i) = true
  image : ∀ s, ImageFrame a s →
    Quic.Rd8.X86_64.memoryImage (a.b.child .rd8) s.mem = Quic.Rd8.X86_64.bytes

end Quic.OnClientHello.X86_64.Octet
