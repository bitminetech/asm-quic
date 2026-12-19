import Proofs.QuicTPReadX86Prepare
import Proofs.QuicTPReadIDMemory

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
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

theorem stageCID (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s (prepareSite k) cur wire q)
    (seg : Segment a.b (bytes a.initial.mem) cur last v) (small : v.length ≤ 20)
    (len : s.regs.r8 = BitVec.ofNat 64 v.length)
    (finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = last)
    (stored : wordAt (bytes s.mem) (cell os.profile a.b 16) = BitVec.ofNat 64 v.length) :
    ∃ t, Route engine os.profile a.b c ((stageCIDLog k os.profile a.b cur v.length).map Observation.step) s t ∧
      LoopAt a t (passSite k) cur wire q ∧ t.regs.rdi = a.b.slot os.profile ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last ∧
      wordAt (bytes t.mem) (cell os.profile a.b 16) = BitVec.ofNat 64 v.length ∧
      Stores t.mem.read (a.b.slot os.profile) v := by
  obtain ⟨u,r,pos,count,stop,size,slot,index⟩ := prepareCID e c h small len finish stored
  by_cases empty : v.length = 0
  · rw [if_pos empty] at pos
    refine ⟨u,?_,pos,slot,stop,size,?_⟩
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
  have mem := pos.mem.transfer e.geometry (savedProtected q a) done.filled.change
  rw [stageCIDLog,List.map_append]
  have df : t.flags.df = u.flags.df := congrArg Prod.fst done.ambient
  refine ⟨t,r.append copy,⟨done.frame,done.live,pc,done.sp,
    (done.kept .rbx (by decide) (by decide)).trans pos.conn,done.src,
    (done.kept .r13 (by decide) (by decide)).trans pos.stop,
    (done.kept .rbp (by decide) (by decide)).trans pos.stage,df.trans pos.df,
    done.ambient.trans pos.ambient,mem⟩,done.slot,?_,?_,data⟩
  · rw [done.filled.beforeSlot e.geometry (by cases os <;> decide),stop]
  · rw [done.filled.beforeSlot e.geometry (by cases os <;> decide),size]

end Quic.TPRead.X86_64
