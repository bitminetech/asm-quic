import Proofs.QuicOnClientHelloRISCV64BlockCompare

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

variable {cur mask : Address} {xs ys : Wire}

def blockReadLog (b : Buffers) (cur : Address) (α : Type) :=
  (blockGuardLog b).map Observation.step ++ fieldLog .block b cur α

theorem readBlock (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (startAt : PrefixAt l a s cur mask xs 392) {n : Nat}
    (size : OnEE.word xs = some (n,ys)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (blockReadLog a.b cur rest.Log) s t ∧
      PrefixAt l a t (cur+2) mask ys 448 ∧
      HasWord t 11 (BitVec.ofNat 64 n) := by
  have enough := word_size size
  obtain ⟨hi,lo,wire,read,_⟩ := word_read size
  obtain ⟨u,guard,h,two⟩ := blockGuard e (decodedChildren a rest) startAt
  rw [if_neg (Nat.not_lt.mpr enough)] at h
  have live := h.tail
  rw [wire] at live
  obtain ⟨t,run,r⟩ := readField .block e z rest
    h.exit.pc h.exit.sp h.next two live read
  have change := r.reply.changed
  refine ⟨_,guard.append run,⟨r.exit h.exit,?_,live.moveWord e.geometry change,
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

def checkBlockLog (b : Buffers) (cur : Address) (α : Type) (xs : Wire) :
    List (Observation (Sum (List Rd16.TraceEvent) α)) :=
  match OnEE.word xs with
  | none => (blockGuardLog b).map Observation.step
  | some _ => blockReadLog b cur α ++ (blockCompareLog b).map Observation.step

def BlockResult (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (cur mask : Address) :
    Option Wire → Prop
  | none => PrefixFailure l a t 306
  | some exts => PrefixAt l a t (cur+2) mask exts 456

theorem checkBlock (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : PrefixAt l a s cur mask xs 392) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (checkBlockLog a.b cur rest.Log xs) s t ∧
      BlockResult l a t cur mask (exactList OnEE.word xs) := by
  cases size : OnEE.word xs with
  | none =>
    have short : xs.length < 2 := by
      match xs with
      | [] | [_] => simp
      | _::_::_ => contradiction
    obtain ⟨t,run,done,_⟩ := blockGuard e (decodedChildren a rest) h
    rw [if_pos short] at done
    have fail : exactList OnEE.word xs = none := by simp [exactList,size]
    simp only [checkBlockLog,size,fail,BlockResult]
    exact ⟨_,run,Or.inl rfl,done.exit,done.outside⟩
  | some pair =>
    obtain ⟨n,tail⟩ := pair
    obtain ⟨_,_,_,_,bound⟩ := word_read size
    obtain ⟨u,pre,ready,value⟩ := readBlock e z rest h size
    obtain ⟨t,cmp,done⟩ := compareLength e (decodedChildren a rest) ready value bound
    by_cases eq : n = tail.length
    · rw [if_pos eq] at done
      have good : exactList OnEE.word xs = some tail := by simp [exactList,size,guard,eq]
      simp only [checkBlockLog,size,good,BlockResult]
      exact ⟨_,pre.append cmp,done⟩
    · rw [if_neg eq] at done
      have fail : exactList OnEE.word xs = none := by simp [exactList,size,guard,eq]
      simp only [checkBlockLog,size,fail,BlockResult]
      exact ⟨_,pre.append cmp,Or.inl rfl,done.exit,done.outside⟩

end Quic.OnClientHello.RISCV64
