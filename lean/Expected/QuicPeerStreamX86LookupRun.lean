import Expected.QuicPeerStreamX86Platform

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PeerStream.Registered

def lookupRun {os : OS} (a : Invocation os) (s t : Cpu) : Prop :=
  ∃ events, StreamFind.X86_64.Complete a.b.lookup (a.b.lookupRet os.profile) s events t

def lookupCoverage : OS → Prop
  | .linux => Quic.Baseline.Equal (StreamFind.X86_64.registered .linux).Requirements
  | .macos => Quic.Baseline.Equal (StreamFind.X86_64.registered .macos).Requirements
  | .windows => Quic.Baseline.Equal (StreamFind.X86_64.registered .windows).Requirements

def lookupWitness : {os : OS} → Invocation os → Cpu → Cpu → StreamFind.Registered.Trace → Prop
  | .linux, a, s, t, es =>
    ∃ u v : StreamFind.X86_64.Invocation,
      u.cpu = s ∧ v.cpu = t ∧ (StreamFind.X86_64.registered .linux).admitted a.calls.lookup u ∧
      (StreamFind.X86_64.registered .linux).completed a.calls.lookup u es v
  | .macos, a, s, t, es =>
    ∃ u v : StreamFind.X86_64.Invocation,
      u.cpu = s ∧ v.cpu = t ∧ (StreamFind.X86_64.registered .macos).admitted a.calls.lookup u ∧
      (StreamFind.X86_64.registered .macos).completed a.calls.lookup u es v
  | .windows, a, s, t, es =>
    ∃ u v : StreamFind.X86_64.Invocation,
      u.cpu = s ∧ v.cpu = t ∧ (StreamFind.X86_64.registered .windows).admitted a.calls.lookup u ∧
      (StreamFind.X86_64.registered .windows).completed a.calls.lookup u es v

end Quic.PeerStream.X86_64
