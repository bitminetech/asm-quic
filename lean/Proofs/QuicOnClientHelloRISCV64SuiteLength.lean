import Proofs.QuicOnClientHelloSuiteRef
import Proofs.QuicOnClientHelloRISCV64Short
import Proofs.QuicOnClientHelloRISCV64SuiteGuard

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

def beforeSuites (b : Buffers) (α : Type) :=
  checkedSessionLog b α ++ (suiteGuardLog b).map Observation.step

def shortSuiteLengthLog (b : Buffers) (α : Type) :=
  beforeSuites b α ++ (decodeErrorLog b).map Observation.step ++ (restoreLog b).map Observation.step

theorem shortSuiteLengthRun (e : Loaded l a) (z : DecoderImage a) (y : Octet.DecoderImage a) (rest : Children RAMMachine)
    {xs ys : Wire} (field : OnEE.word (incomingWire a.b (bytes a a.initial)) = some (771,xs))
    (sid : OnClientHello.byte (xs.drop 32) = some (0,ys))
    (bad : ys.length < 2) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest)) (shortSuiteLengthLog a.b rest.Log) a.initial t ∧
      First engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest)) a.initial t ∧
      (∀ u, First engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest)) a.initial u → t = u) ∧
      restores a t ∧ HasWord t 10 306 ∧
      (∀ ctx retry prior, reference ctx retry prior (incomingWire a.b (bytes a a.initial)) = (306,prior)) ∧
      ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
        bytes a t v.toNat = bytes a a.initial v.toNat := by
  obtain ⟨v,pre,h⟩ := checkSessionLength e z y rest field sid
  rw [if_pos rfl] at h
  let c := decodedChildren a (Octet.decodedChildren a rest)
  obtain ⟨s,guard,head,_⟩ := suiteGuard e c h
  rw [if_pos bad] at head
  have init := pre.append guard
  obtain ⟨u,err,ready,status,mem⟩ := decodeError e c head.exit
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  have run := (init.append err).append finish
  have first := run.complete e.geometry.separate deterministic abi.1
  refine ⟨t,?_,first.1,first.2,abi,result,shortSuiteLength field sid bad,?_⟩
  · exact run
  · rw [same,mem]
    exact head.outside

structure SuiteLengthAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (xs : Wire) (off : Nat) : Prop where
  exit : ExitAt l a s off
  outside : ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
    bytes a s v.toNat = bytes a a.initial v.toNat
  tail : Span a.b (bytes a s) (a.b.start+2+32+1+2) xs
  conn : HasWord s 9 a.b.connection
  limit : HasWord s 20 a.b.stop
  work : HasWord s 26 a.b.work
  tls : HasWord s 18 a.b.tls
  base : HasWord s 25 a.b.stateBase
  key : HasWord s 22 0
  group : HasWord s 24 0
  flags : HasWord s 21 0
  next : HasWord s 10 (a.b.start+2+32+1+2)

def suiteLengthLog (b : Buffers) (α : Type) :=
  beforeSuites b α ++ fieldLog .suites b (b.start+2+32+1) (Sum (List Rd8.TraceEvent) α)

theorem readSuiteLength (e : Loaded l a) (z : DecoderImage a) (y : Octet.DecoderImage a) (rest : Children RAMMachine)
    {n : Nat} {xs ys body : Wire}
    (field : OnEE.word (incomingWire a.b (bytes a a.initial)) = some (771,xs))
    (sid : OnClientHello.byte (xs.drop 32) = some (0,ys)) (size : OnEE.word ys = some (n,body)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest))
      (suiteLengthLog a.b rest.Log) a.initial t ∧ SuiteLengthAt l a t body 214 ∧
      HasWord t 11 (BitVec.ofNat 64 n) := by
  have enough := word_size size
  obtain ⟨hi,lo,wire,read,_⟩ := word_read size
  obtain ⟨v,pre,ok⟩ := checkSessionLength e z y rest field sid
  rw [if_pos rfl] at ok
  obtain ⟨s,guard,h,two⟩ := suiteGuard e (decodedChildren a (Octet.decodedChildren a rest)) ok
  rw [if_neg (Nat.not_lt.mpr enough)] at h
  have live := h.tail
  rw [wire] at live
  have init := pre.append guard
  obtain ⟨t,run,r⟩ := readField .suites e z (Octet.decodedChildren a rest)
    h.exit.pc h.exit.sp h.next two live read
  have change := r.reply.changed
  refine ⟨_,init.append run,⟨r.exit h.exit,?_,live.moveWord e.geometry change,
    ?_,?_,?_,?_,?_,?_,?_,?_,r.next⟩,r.result⟩
  · intro v ok
    exact (change.outside v ok).trans (h.outside v ok)
  · exact r.kept (j := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.conn
  · exact r.kept (j := 20) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.limit
  · exact r.kept (j := 26) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.work
  · exact r.kept (j := 18) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.tls
  · exact r.kept (j := 25) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.base
  · exact r.kept (j := 22) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.key
  · exact r.kept (j := 24) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.group
  · exact r.kept (j := 21) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.flags

end Quic.OnClientHello.RISCV64
