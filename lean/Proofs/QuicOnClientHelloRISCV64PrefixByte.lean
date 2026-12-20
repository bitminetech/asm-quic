import Proofs.QuicOnClientHelloRISCV64MethodSites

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

structure PrefixAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (cur mask : Address) (xs : Wire) (off : Nat) : Prop where
  exit : ExitAt l a s off
  outside : ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
    bytes a s v.toNat = bytes a a.initial v.toNat
  tail : Span a.b (bytes a s) cur xs
  conn : HasWord s 9 a.b.connection
  limit : HasWord s 20 a.b.stop
  work : HasWord s 26 a.b.work
  tls : HasWord s 18 a.b.tls
  base : HasWord s 25 a.b.stateBase
  key : HasWord s 22 0
  group : HasWord s 24 0
  flags : HasWord s 21 mask
  next : HasWord s 10 cur

variable {cur mask : Address} {xs ys : Wire}

theorem prefixByte (k : ByteField) (e : Loaded l a) (y : Octet.DecoderImage a)
    (rest : Children RAMMachine) {n : Nat}
    (h : PrefixAt l a s cur mask xs (Octet.wordOffset k))
    (field : OnClientHello.byte xs = some (n,ys)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest))
      (Octet.fieldLog k a.b cur rest.Log) s t ∧
      PrefixAt l a t (cur+1) mask ys (Octet.cursorOffset k + 6) ∧
      HasWord t 11 (BitVec.ofNat 64 n) := by
  obtain ⟨hi,wire,read,_⟩ := byte_read field
  have live := h.tail
  rw [wire] at live
  obtain ⟨t,run,r⟩ := Octet.readField k e y rest
    h.exit.pc h.exit.sp h.next live read
  have change := r.reply.changed
  have more : Span a.b (bytes a s) (cur+1) ys :=
    Span.advance (xs := [hi]) live
  refine ⟨_,run,⟨r.exit h.exit,?_,more.preserved e.geometry (fun v ok _ => change.outside v ok),
    ?_,?_,?_,?_,?_,?_,?_,?_,r.next⟩,r.result⟩
  · intro v ok
    exact (change.outside v ok).trans (h.outside v ok)
  · exact r.kept (j := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.conn
  · exact r.kept (j := 20) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.limit
  · exact r.kept (j := 26) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.work
  · exact r.kept (j := 18) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.tls
  · exact r.kept (j := 25) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.base
  · exact r.kept (j := 22) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.key
  · exact r.kept (j := 24) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.group
  · exact r.kept (j := 21) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.flags

end Quic.OnClientHello.RISCV64
