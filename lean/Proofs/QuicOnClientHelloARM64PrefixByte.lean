import Proofs.QuicOnClientHelloARM64MethodSites

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
open Quic.OnEE (word_read)

structure PrefixAt (a : Invocation os) (s : Arm64.State) (cur mask : Address) (xs : Wire) (off : Nat) : Prop where
  exit : ExitAt a s off
  outside : ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
    bytes s.mem v.toNat = bytes a.initial.mem v.toNat
  tail : Span a.b (bytes s.mem) cur xs
  conn : reg s 19 = a.b.connection
  limit : reg s 22 = a.b.stop
  work : reg s 28 = a.b.work
  tls : reg s 20 = a.b.tls
  base : reg s 27 = a.b.stateBase
  key : reg s 24 = 0
  group : reg s 26 = 0
  flags : reg s 23 = mask
  next : reg s 0 = cur

variable {cur mask : Address} {xs ys : Wire}

theorem prefixByte (k : ByteField) (e : Loaded l a) (y : Octet.DecoderImage a)
    (rest : Children Arm64.State) {n : Nat}
    (h : PrefixAt a s cur mask xs (Octet.wordOffset k))
    (field : OnClientHello.byte xs = some (n,ys)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest))
      (Octet.fieldLog k os.profile a.b cur rest.Log) s t ∧
      PrefixAt a t (cur+1) mask ys (Octet.wordOffset k + 52) ∧
      reg t 1 = (BitVec.ofNat 64 n) := by
  obtain ⟨hi,wire,read,_⟩ := byte_read field
  have live := h.tail
  rw [wire] at live
  obtain ⟨t,run,r⟩ := Octet.readField k e y rest
    h.exit.frame h.exit.live h.exit.sp h.exit.pc h.next live read
  have change := r.reply.changed
  have more : Span a.b (bytes s.mem) (cur+1) ys :=
    Span.advance (xs := [hi]) live
  refine ⟨_,run,⟨r.exit h.exit,?_,more.preserved e.geometry (fun v ok _ => change.outside v ok),
    ?_,?_,?_,?_,?_,?_,?_,?_,r.next⟩,r.result⟩
  · intro v ok
    exact (change.outside v ok).trans (h.outside v ok)
  · exact (r.kept 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.conn
  · exact (r.kept 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.limit
  · exact (r.kept 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.work
  · exact (r.kept 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.tls
  · exact (r.kept 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.base
  · exact (r.kept 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.key
  · exact (r.kept 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.group
  · exact (r.kept 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.flags

end Quic.OnClientHello.ARM64
