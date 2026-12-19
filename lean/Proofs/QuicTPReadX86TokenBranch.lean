import Proofs.QuicTPReadX86TokenPath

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

def tokenJumpLog (b : Buffers) : List Event :=
  [⟨b.entry+1059,5,[]⟩]

theorem tokenJumpScope (e : Loaded l a) : Scoped os.profile a.b (tokenJumpLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1059)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tokenJump (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 1059 cur wire q)
    (finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = last) :
    ∃ t, Route engine os.profile a.b c ((tokenJumpLog a.b).map Observation.step) s t ∧
      LoopAt a t 1308 cur wire q ∧ wordAt (bytes t.mem) (cell os.profile a.b 24) = last := by
  have path : Path engine os.profile a.b (tokenJumpLog a.b) s (tokenMove16 s) := by
    simpa [observe,h.pc,tokenJumpLog] using tokenMoveStep16 e h.frame h.live h.pc
  have target : s.rip + 5 + 244 = a.b.entry + 1308 := by
    rw [h.pc];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+1308) = true :=
    (e.executable _ (e.geometry.site (d := 1308) (by rw [size os];decide))).2
  rw [tokenMove16,target,Cpu.setRipChecked,if_pos canon] at path
  exact ⟨_,.block path (tokenJumpScope e),⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,
    h.stop,h.stage,h.df,h.ambient,h.mem⟩,finish⟩

def unalignedLog (p : Profile) (b : Buffers) (cur : Address) :=
  tokenAlignLog b ++ tokenBytesLog p b cur ++ tokenJumpLog b ++ resumeLoopLog p b

theorem unalignedCount (p : Profile) (b : Buffers) (cur : Address) :
    (unalignedLog p b cur).length = 29 := by
  rw [unalignedLog,List.length_append,List.length_append,List.length_append,tokenBytesCount]
  rfl

theorem unalignedToken (e : Loaded l a) (c : Children Cpu)
    (h : MarkedAt a s 988 cur wire q 2)
    (finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = last)
    (seg : Segment a.b (bytes a.initial.mem) cur last v) (sz : v.length = 16)
    (fresh : 2 ∉ q.seen) (unaligned : tokenMask os.profile a.b cur ≠ 0)
    (rem : Remaining a.b (bytes a.initial.mem) last xs) :
    ∃ t, Route engine os.profile a.b c ((unalignedLog os.profile a.b cur).map Observation.step) s t ∧
      LoopAt a t 108 last xs (tokenState q v) := by
  obtain ⟨u,first,mark,dst,src,num,word⟩ := tokenAlign e c h finish
  rw [if_pos unaligned] at mark
  obtain ⟨w,body,loop,next⟩ := tokenBytes e c mark dst src num word seg sz fresh
  obtain ⟨y,jump,done,kept⟩ := tokenJump e c loop next
  obtain ⟨t,back,resumed⟩ := resumeLoop e c done kept rem
  refine ⟨t,?_,resumed⟩
  simp only [unalignedLog,List.map_append]
  exact ((first.append body).append jump).append back

end Quic.TPRead.X86_64
