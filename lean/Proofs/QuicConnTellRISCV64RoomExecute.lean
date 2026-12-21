import Proofs.QuicConnTellRoomData
import Proofs.QuicConnTellRISCV64RoomAdmit
import Proofs.QuicConnTellRISCV64RoomNested
import Proofs.QuicConnTellRISCV64Step
import Proofs.QuicConnTellCalls

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {i : Fin 3}
    {q : Request} {state : Quic.ConnTell.Cursor}

def RoomSeen (a : Invocation) (i : Fin 3) (s t : RAMMachine) (es : RoomLog) : Prop :=
  ∃ ctx, RoomCall (a.calls (roomSite .linuxRV i)) ctx s es t ∧
    Room.RISCV64.registered.publicKey (a.calls (roomSite .linuxRV i)) ⟨ctx,s⟩ =
      roomKey .linuxRV a.b a.calls i

theorem RoomSeen.pair {other : Invocation} {u v : RAMMachine} {xs ys : RoomLog}
    (one : RoomSeen a i s t xs) (two : RoomSeen other i u v ys)
    (same : a.b = other.b) (links : a.calls = other.calls) : xs = ys := by
  obtain ⟨_,left,lkey⟩ := one
  obtain ⟨_,right,rkey⟩ := two
  exact roomPaired (i := i) left right same links lkey rkey

structure RoomReturn (a : Invocation) (s t : RAMMachine) (i : Fin 3)
    (q : Request) (state : Quic.ConnTell.Cursor) (es : RoomLog) : Prop where
  bound : es.length ≤ 12
  status : t.regs.get? .x10 = some 0
  written : bytes a t = Quic.StreamFree.Registered.written (bytes a s)
    (cell .linuxRV a.b (sharedOffset .linuxRV)) (BitVec.ofNat 64 (room q state))
  pc : t.regs.get? .PC = some (continuation (a.calls (roomSite .linuxRV i)))
  keep : ∀ j : Register, j ≠ .PC → j ≠ .nextPC → j ≠ .x10 → j ≠ .x13 → j ≠ .x14 → j ≠ .x15 →
    t.regs.get? j = s.regs.get? j
  patch : t.mem = (Quic.HeapFree.RISCV64.patch s (a.physical (cell .linuxRV a.b 112)) 8
    (BitVec.ofNat 64 (room q state))).mem

theorem AtRoom.execute (k : AtRoom a s i) (e : Loaded l a) (z : RoomImage a)
    (data : RoomData .linuxRV a.b (bytes a s) q state) (rest : Children RAMMachine) :
    ∃ es t, Route engine .linuxRV a.b (roomChildren a rest) [.nested .room (.inl es)] s t ∧
      RoomReturn a s t i q state es ∧ RoomSeen a i s t es := by
  obtain ⟨ctx,p,map,entry,key⟩ := k.establishEntry e z data
  obtain ⟨log,t,run,_⟩ := roomTotal entry
  have result := run.finish Room.RISCV64.linux_equal
  obtain ⟨size,count,reserve,_⟩ := roomWords e.geometry data
  have store := result.value (q := q) (state := state)
    (by change (mappedBytes ctx.mapping ctx.p.actions 8).toNat = q.extent
        rw [map,p];exact size.trans data.extent.symm)
    (by change (mappedBytes ctx.mapping (ctx.p.actions+16#64) 8).toNat = _
        rw [map,p];exact count)
    (by change (mappedBytes ctx.mapping ctx.p.reserveInput 8).toNat = _
        rw [map,p];exact reserve)
  change t.mem = (patchWord s ctx.p.physical (BitVec.ofNat 64 (room q state))).mem at store
  rw [p] at store
  have raw : t.mem = (Quic.HeapFree.RISCV64.patch s (a.physical (cell .linuxRV a.b 112)) 8
      (BitVec.ofNat 64 (room q state))).mem := store
  have wr := store_bytes (s := s) e (v := cell .linuxRV a.b 112) (n := 8)
    (e.geometry.frameFit (d := 112) (by decide)) (roomWrite e.geometry)
    (BitVec.ofNat 64 (room q state))
  refine ⟨log,t,roomNested e rest k.pc run key,⟨result.bound,result.status,?_,result.abi.1,
    result.abi.2,raw⟩,ctx,run,key⟩
  exact (bytes_mem_congr raw).trans wr

end Quic.ConnTell.RISCV64
