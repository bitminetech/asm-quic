import Proofs.QuicOnClientHelloSuiteRef
import Proofs.QuicOnClientHelloARM64Short
import Proofs.QuicOnClientHelloARM64SuiteGuard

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

def beforeSuites (p : Profile) (b : Buffers) (α : Type) :=
  checkedSessionLog p b α ++ (suiteGuardLog b).map Observation.step

def shortSuiteLengthLog (p : Profile) (b : Buffers) (α : Type) :=
  beforeSuites p b α ++ (decodeErrorLog b).map Observation.step ++ (restoreLog p b).map Observation.step

theorem shortSuiteLengthRun (e : Loaded l a) (z : DecoderImage a) (y : Octet.DecoderImage a) (rest : Children Arm64.State)
    {xs ys : Wire} (field : OnEE.word (incomingWire a.b (bytes a.initial.mem)) = some (771,xs))
    (sid : OnClientHello.byte (xs.drop 32) = some (0,ys))
    (bad : ys.length < 2) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest)) (shortSuiteLengthLog os.profile a.b rest.Log) a.initial t ∧
      First engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest)) a.initial t ∧
      (∀ u, First engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest)) a.initial u → t = u) ∧
      restores a t ∧ reg t 0 = 306 ∧
      (∀ ctx retry prior, reference ctx retry prior (incomingWire a.b (bytes a.initial.mem)) = (306,prior)) ∧
      ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        bytes t.mem v.toNat = bytes a.initial.mem v.toNat := by
  obtain ⟨v,pre,h⟩ := checkSessionLength e z y rest field sid
  rw [if_pos rfl] at h
  let c := decodedChildren a (Octet.decodedChildren a rest)
  obtain ⟨s,guard,head⟩ := suiteGuard e c h
  rw [if_pos bad] at head
  have init := pre.append guard
  obtain ⟨u,err,ready,status,mem⟩ := decodeError e c head.exit
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  have run := (init.append err).append finish
  have first := run.complete e.geometry.separate deterministic (congrArg some abi.1)
  refine ⟨t,?_,first.1,first.2,abi,result,shortSuiteLength field sid bad,?_⟩
  · exact run
  · rw [same,mem]
    exact head.outside

structure SuiteLengthAt (a : Invocation os) (s : Arm64.State) (xs : Wire) (off : Nat) : Prop where
  exit : ExitAt a s off
  outside : ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
    bytes s.mem v.toNat = bytes a.initial.mem v.toNat
  tail : Span a.b (bytes s.mem) (a.b.start+2+32+1+2) xs
  conn : reg s 19 = a.b.connection
  limit : reg s 22 = a.b.stop
  work : reg s 28 = a.b.work
  tls : reg s 20 = a.b.tls
  base : reg s 27 = a.b.stateBase
  key : reg s 24 = 0
  group : reg s 26 = 0
  flags : reg s 23 = 0
  next : reg s 0 = (a.b.start+2+32+1+2)

def suiteLengthLog (p : Profile) (b : Buffers) (α : Type) :=
  beforeSuites p b α ++ fieldLog .suites p b (b.start+2+32+1) (Sum (List Rd8.TraceEvent) α)

theorem readSuiteLength (e : Loaded l a) (z : DecoderImage a) (y : Octet.DecoderImage a) (rest : Children Arm64.State)
    {n : Nat} {xs ys body : Wire}
    (field : OnEE.word (incomingWire a.b (bytes a.initial.mem)) = some (771,xs))
    (sid : OnClientHello.byte (xs.drop 32) = some (0,ys)) (size : OnEE.word ys = some (n,body)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest))
      (suiteLengthLog os.profile a.b rest.Log) a.initial t ∧ SuiteLengthAt a t body 296 ∧
      reg t 1 = (BitVec.ofNat 64 n) := by
  have enough := word_size size
  obtain ⟨hi,lo,wire,read,_⟩ := word_read size
  obtain ⟨v,pre,ok⟩ := checkSessionLength e z y rest field sid
  rw [if_pos rfl] at ok
  obtain ⟨s,guard,h⟩ := suiteGuard e (decodedChildren a (Octet.decodedChildren a rest)) ok
  rw [if_neg (Nat.not_lt.mpr enough)] at h
  have live := h.tail
  rw [wire] at live
  have init := pre.append guard
  obtain ⟨t,run,r⟩ := readField .suites e z (Octet.decodedChildren a rest)
    h.exit.frame h.exit.live h.exit.sp h.exit.pc h.next live read
  have change := r.reply.changed
  refine ⟨_,init.append run,⟨r.exit h.exit,?_,live.moveWord e.geometry change,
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
