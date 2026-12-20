import Proofs.QuicOnClientHelloRISCV64ReadField
import Proofs.QuicOnClientHelloRemaining

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
open Quic.OnEE (word_read)

structure LegacyAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (xs : Wire) (off : Nat) : Prop where
  exit : ExitAt l a s off
  outside : ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
    bytes a s v.toNat = bytes a a.initial v.toNat
  tail : Span a.b (bytes a s) (a.b.start+2) xs
  conn : HasWord s 9 a.b.connection
  limit : HasWord s 20 a.b.stop
  work : HasWord s 26 a.b.work
  tls : HasWord s 18 a.b.tls
  base : HasWord s 25 a.b.stateBase
  key : HasWord s 22 0
  group : HasWord s 24 0
  flags : HasWord s 21 0
  next : HasWord s 10 (a.b.start+2)

def legacyLog (b : Buffers) (α : Type) :=
  (enterLog b).map Observation.step ++ fieldLog .legacy b b.start α

theorem legacyHeader (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    {n : Nat} {xs : Wire}
    (field : OnEE.word (incomingWire a.b (bytes a a.initial)) = some (n,xs)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (legacyLog a.b rest.Log) a.initial t ∧ LegacyAt l a t xs 90 ∧
      HasWord t 11 (BitVec.ofNat 64 n) := by
  have size := word_size field
  rw [incoming_size] at size
  obtain ⟨hi,lo,wire,read,_⟩ := word_read field
  obtain ⟨s,init,h⟩ := enter e (decodedChildren a rest)
  rw [if_neg (Nat.not_lt.mpr size)] at h
  have input := whole e.geometry (bytes a a.initial)
  rw [wire] at input
  have live := input.preserved e.geometry (t := bytes a s) (fun v ok _ => h.slots.outside v ok)
  obtain ⟨t,run,r⟩ := readField .legacy e z rest h.exit.pc h.exit.sp h.start h.two live read
  have change := r.reply.changed
  refine ⟨_,init.append run,⟨r.exit h.exit,?_,live.moveWord e.geometry change,
    ?_,?_,?_,?_,?_,?_,?_,?_,r.next⟩,r.result⟩
  · intro v ok
    exact (change.outside v ok).trans (h.slots.outside v ok)
  · exact r.kept (j := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.conn
  · exact r.kept (j := 20) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.limit
  · exact r.kept (j := 26) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.work
  · exact r.kept (j := 18) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.tls
  · exact r.kept (j := 25) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.base
  · exact r.kept (j := 22) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.key
  · exact r.kept (j := 24) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.group
  · exact r.kept (j := 21) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.flags

end Quic.OnClientHello.RISCV64
