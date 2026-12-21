import Proofs.QuicConnTellRoomData
import Proofs.QuicConnTellX86RoomAdmit
import Expected.QuicConnTellX86RoomImage
import Proofs.QuicConnTellCalls
import Proofs.QuicConnTellX86Frame

namespace Quic.ConnTell.X86_64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.Room.Registered (TraceEvent)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Cpu}


variable {a : Invocation os} {i : Fin 3} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamAdvance.X86_64 (bytes_address)
open Quic.TPWrite.X86_64 (read_word)
open Quic.HeapFree.Registered (inside)

variable {q : Request} {state : Quic.ConnTell.Cursor}

def RoomSeen (a : Invocation os) (i : Fin 3) (s t : Cpu) (es : RoomLog) : Prop :=
  RoomCall (a.calls (roomSite os.profile i)) s es t ∧
    (Room.X86_64.registered (roomOS os)).publicKey (roomLoad (a.calls (roomSite os.profile i))) s =
      roomKey os.profile a.b a.calls i

theorem RoomSeen.pair {other : Invocation os} {u v : Cpu} {xs ys : RoomLog}
    (one : RoomSeen a i s t xs) (two : RoomSeen other i u v ys)
    (same : a.b = other.b) (links : a.calls = other.calls) : xs = ys := by
  obtain ⟨left,lkey⟩ := one
  obtain ⟨right,rkey⟩ := two
  exact roomPaired (i := i) left right same links lkey rkey

structure RoomReturn (a : Invocation os) (s t : Cpu) (i : Fin 3)
    (q : Request) (state : Quic.ConnTell.Cursor) (es : RoomLog) : Prop where
  bound : es.length ≤ 12
  status : t.regs.rax = 0
  written : bytes t.mem = Quic.StreamFree.Registered.written (bytes s.mem)
    (cell os.profile a.b (sharedOffset os.profile)) (BitVec.ofNat 64 (room q state))
  frame : Framed a t
  pc : t.rip = continuation (a.calls (roomSite os.profile i))
  sp : t.regs.rsp = a.b.fp os.profile
  live : t.ms = none
  keep : Room.X86_64.nonvolatile t = Room.X86_64.nonvolatile s
  ambient : Room.X86_64.ambient t = Room.X86_64.ambient s

theorem AtRoom.execute (k : AtRoom a s i) (e : Loaded l a) (z : RoomImage a)
    (data : RoomData os.profile a.b (bytes s.mem) q state) (rest : Children Cpu) :
    ∃ es t, Route engine os.profile a.b (roomChildren a rest) [.nested .room (.inl es)] s t ∧
      RoomReturn a s t i q state es ∧ RoomSeen a i s t es := by
  obtain ⟨log,t,run,_⟩ := roomTotal (k.establishEntry e z data)
  have result := run.finish (roomEqual os)
  obtain ⟨size,count,reserve,_⟩ := k.words e.geometry data
  have store := result.value (q := q) (state := state) (size.trans data.extent.symm) count reserve
  change t.mem = s.mem.writeSize .q s.regs.rdx (BitVec.ofNat 64 (room q state)) at store
  rw [k.out] at store
  obtain ⟨frame,mem⟩ := store_at (t := t) e k.frame (e.geometry.cellWrite (roomFit _)) store
  obtain ⟨pc,sp,live,keep,amb⟩ := result.abi
  have key := k.key e
  refine ⟨log,t,roomNested e rest (congrArg some k.pc) run key,⟨result.bound,Option.some.inj result.status,mem,
    frame,pc.trans (roomTarget _).symm,?_,live,keep,amb⟩,run,key⟩
  change t.regs.rsp = s.regs.rsp + 8 at sp
  rw [sp,k.sp,childSP,xstack]
  exact BitVec.sub_add_cancel _ _

end Quic.ConnTell.X86_64
