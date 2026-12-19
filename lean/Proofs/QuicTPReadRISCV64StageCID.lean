import Proofs.QuicTPReadRISCV64Prepare
import Proofs.QuicTPReadIDMemory

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}

theorem CIDKept.word {j : Nat} {x : Address} (h : CIDKept s t)
    (live : xreg j ∉ [Register.PC,.nextPC,.x5,.x6,.x7])
    (v : HasWord s j x) : HasWord t j x := by
  unfold HasWord at *
  rw [h _ live];exact v

def stageCIDLog (k : Identity) (b : Buffers) (cur : Address) (n : Nat) : List Event :=
  prepareLog k b n ++ copyLog (cidByteLog k b cur) 0 n

theorem stageCIDCost (k : Identity) (b : Buffers) (cur : Address) (v : Wire) :
    (stageCIDLog k b cur v.length).length ≤ 4 + v.length * 5 := by
  rw [stageCIDLog,List.length_append,cidCopyCount k b cur v]
  have lead : (prepareLog k b v.length).length ≤ 4 := by
    unfold prepareLog;split <;> simp [prepLog,prepMoveLog]
  omega

theorem stageCID (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s (prepareSite k) cur wire q)
    (seg : Segment a.b (bytes a a.initial) cur last v) (small : v.length ≤ 20)
    (len : HasWord s 23 (BitVec.ofNat 64 v.length))
    (finish : HasWord s 24 last) :
    ∃ t, Route engine .linuxRV a.b c ((stageCIDLog k a.b cur v.length).map Observation.step) s t ∧
      LoopAt l a t (passSite k) cur wire q ∧ HasWord t 10 (a.b.slot .linuxRV) ∧
      HasWord t 24 last ∧
      HasWord t 23 (BitVec.ofNat 64 v.length) ∧
      Stores (fun v => mappedBytes (mapping a t) v 1) (a.b.slot .linuxRV) v := by
  obtain ⟨u,r,pos,count,stop,slot,index⟩ := prepareCID e c h small len finish
  by_cases empty : v.length = 0
  · rw [if_pos empty] at pos
    refine ⟨u,?_,pos,slot,stop,count,?_⟩
    · rw [stageCIDLog,empty,copyLog,List.append_nil]
      rw [empty] at r
      exact r
    · intro i hi
      omega
  rw [if_neg empty] at pos
  have ne : v ≠ [] := by simpa using empty
  obtain ⟨t,copy,done,pc,data⟩ :=
    copyCID (k := k) e c (pos.mem.payload e.geometry seg) ne small
      pos.pc (index ne).1 (index ne).2 (by rw [← seg.exclusive];exact stop)
  have mem := pos.mem.transfer e.geometry (savedProtected a) done.filled.change
  rw [stageCIDLog,List.map_append]
  have keep : CIDKept u t := done.kept
  exact ⟨t,r.append copy,⟨pc,keep.word (by decide) pos.sp,keep.word (by decide) pos.conn,
    keep.word (by decide) pos.cursor,keep.word (by decide) pos.stop,
    keep.word (by decide) pos.seen,mem⟩,keep.word (by decide) slot,keep.word (by decide) stop,
    keep.word (by decide) count,data⟩

end Quic.TPRead.RISCV64
