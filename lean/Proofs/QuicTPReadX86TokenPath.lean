import Proofs.QuicTPReadX86TokenRound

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

open Quic.TPWrite.X86_64 (repeatStep emptyStep moveByte byteWrite)

def tokenBytesLog (p : Profile) (b : Buffers) (cur : Address) :=
  [⟨b.entry+1051,3,[]⟩] ++ copyLog (tokenByteLog p b cur) 0 16 ++
    [⟨b.entry+1054,2,[]⟩,⟨b.entry+1056,3,[]⟩]

theorem tokenBytesCount (p : Profile) (b : Buffers) (cur : Address) :
    (tokenBytesLog p b cur).length = 19 := by
  rw [tokenBytesLog,List.length_append,List.length_append,
    copyLog_length (tokenByteLog p b cur) (k := 1) (fun _ => rfl)]
  rfl

theorem tokenRepDone (e : Loaded l a) (c : Children Cpu)
    (sz : v.length = 16) (fresh : 2 ∉ q.seen) (done : ByteTokenAt a s cur last wire v q 16) :
    ∃ t, Route engine os.profile a.b c
      (([⟨a.b.entry+1054,2,[]⟩,⟨a.b.entry+1056,3,[]⟩] : List Event).map Observation.step) s t ∧
      LoopAt a t 1059 cur wire (tokenState q v) ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last := by
  have h := done.mark
  have zero : s.regs.rcx = 0 := done.count
  let u := {s with rip := s.rip + 2}
  have r0 := wrapperAt e.geometry (size os _) 1054 moveByte (by decide +kernel)
    (Framed.text e h.frame).wrapper h.pc h.live (by decide +kernel) (emptyStep s h.live zero) (.nil _)
  have p1 : u.rip = a.b.entry + 1056 := by
    change s.rip + 2 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := tokenMoveStep15 (s := u) e (h.frame.sameMem rfl) h.live p1
  let t := tokenMove15 u
  have p2 : t.rip = a.b.entry + 1059 := by
    change u.rip + 3 = _
    rw [p1,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b
      [⟨a.b.entry+1054,2,[]⟩,⟨a.b.entry+1056,3,[]⟩] s t := by
    have z : s.regs.rcx = 0#64 := zero
    simpa [observe,h.pc,p1,moveByte,z] using r0.append r1
  have scope : Scoped os.profile a.b [⟨a.b.entry+1054,2,[]⟩,⟨a.b.entry+1056,3,[]⟩] := by
    refine .cons (e.geometry.observed (d := 1054) (by rw [size os];decide) (by decide) noAccess) ?_
    exact .cons (e.geometry.observed (d := 1056) (by rw [size os];decide) (by decide) noAccess) .empty
  exact ⟨t,.block path scope,⟨h.frame.sameMem rfl,h.live,p2,h.sp,h.conn,h.cursor,h.stop,h.stage,
    h.df,h.ambient,h.mem.tokenDone e.geometry fresh sz done.filled⟩,done.finish⟩

theorem tokenBytes (e : Loaded l a) (c : Children Cpu)
    (h : MarkedAt a s 1051 cur wire q 2)
    (dst : s.regs.rdi = tokenBase os.profile a.b) (src : s.regs.rsi = cur)
    (num : s.regs.rdx = 16) (finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = last)
    (seg : Segment a.b (bytes a.initial.mem) cur last v) (sz : v.length = 16) (fresh : 2 ∉ q.seen) :
    ∃ t, Route engine os.profile a.b c ((tokenBytesLog os.profile a.b cur).map Observation.step) s t ∧
      LoopAt a t 1059 cur wire (tokenState q v) ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last := by
  let u := tokenMove14 s
  have p : u.rip = a.b.entry + 1054 := by
    change s.rip + 3 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b [⟨a.b.entry+1051,3,[]⟩] s u := by
    simpa [observe,h.pc] using tokenMoveStep14 e h.frame h.live h.pc
  have first := Route.block (c := c) path (Scoped.cons
    (e.geometry.observed (d := 1051) (by rw [size os];decide) (by decide) noAccess) Scoped.empty)
  have start : ByteTokenAt a u cur last wire v q 0 :=
    ⟨⟨h.frame.sameMem rfl,h.live,p,h.sp,h.conn,h.cursor,h.stop,h.stage,h.df,h.ambient,h.mem⟩,
      finish,by simpa [relativeAddress] using src,by simpa [relativeAddress] using dst,num,
      by simp [TokenPrefix]⟩
  obtain ⟨y,loop,done⟩ := rounds_run (cpu := engine) (p := os.profile) (b := a.b) (c := c)
    (tokenByteLog os.profile a.b cur) (fun i t => ByteTokenAt a t cur last wire v q i) 16
    (fun _ hi _ h => tokenByteRound e c seg sz fresh hi h) start
  obtain ⟨t,tail,out,kept⟩ := tokenRepDone e c sz fresh done
  refine ⟨t,?_,out,kept⟩
  rw [tokenBytesLog,List.map_append,List.map_append]
  exact (first.append loop).append tail

end Quic.TPRead.X86_64
