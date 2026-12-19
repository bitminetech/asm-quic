import Proofs.QuicTPReadARM64Prepare
import Proofs.QuicTPReadIDMemory

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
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

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}

def stageCIDLog (k : Identity) (p : Profile) (b : Buffers) (cur : Address) (n : Nat) : List Event :=
  prepareLog k b n ++ copyLog (cidByteLog k p b cur) 0 n

theorem stageCIDCost (k : Identity) (p : Profile) (b : Buffers) (cur : Address) (v : Wire) :
    (stageCIDLog k p b cur v.length).length ≤ 4 + v.length * 5 := by
  rw [stageCIDLog,List.length_append,cidCopyCount k b p cur v]
  have lead : (prepareLog k b v.length).length ≤ 4 := by
    simp [prepareLog,prepLog]
  omega

theorem stageCID (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s (prepareSite k) cur wire q)
    (seg : Segment a.b (bytes a.initial.mem) cur last v) (small : v.length ≤ 20)
    (len : reg s 25 = BitVec.ofNat 64 v.length)
    (finish : reg s 26 = last) :
    ∃ t, Route engine os.profile a.b c ((stageCIDLog k os.profile a.b cur v.length).map Observation.step) s t ∧
      LoopAt a t (passSite k) cur wire q ∧ reg t 0 = a.b.slot os.profile ∧
      reg t 26 = last ∧
      reg t 25 = BitVec.ofNat 64 v.length ∧
      Stores t.mem.read8 (a.b.slot os.profile) v := by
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
      pos.frame pos.live pos.pc pos.sp pos.cursor slot count index
  have mem := pos.mem.transfer e.geometry (savedProtected a) done.filled.change
  rw [stageCIDLog,List.map_append]
  exact ⟨t,r.append copy,⟨done.frame,done.live,pc,done.sp,
    (done.kept 19 (by decide) (by decide)).trans pos.conn,done.src,
    (done.kept 22 (by decide) (by decide)).trans pos.stop,
    (done.kept 23 (by decide) (by decide)).trans pos.seen,
    ⟨done.ambient.trans pos.ambient.1,(done.kept 18 (by decide) (by decide)).trans pos.ambient.2⟩,
    mem⟩,done.slot,(done.kept 26 (by decide) (by decide)).trans stop,done.len,data⟩

end Quic.TPRead.ARM64
