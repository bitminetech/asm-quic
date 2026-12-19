import Proofs.QuicTPReadRISCV64CopyEntry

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


structure CopyArrived (a : Invocation) (t : RAMMachine)
    (cur last : Address) (wire : Wire) (q : Pending) : Prop where
  pc : t.regs.get? .PC = some (a.b.child .copy)
  frame : CallFrame a t
  returning : t.regs.get? .x1 = some (copyResume a.b)
  sp : HasWord t 2 (a.b.fp .linuxRV)
  conn : HasWord t 9 a.b.connection
  cursor : HasWord t 19 cur
  stop : HasWord t 20 a.b.stop
  seen : HasWord t 21 (mask (2::q.seen))
  mem : LoopMemory .linuxRV a.b (bytes a a.initial) (bytes a t) cur wire q (saved a.initial)
  dst : HasWord t 10 (tokenBase .linuxRV a.b)
  src : HasWord t 11 cur
  arg : HasWord t 12 (cell .linuxRV a.b 160)
  finish : HasWord t 24 last
  count : wordAt (bytes a t) (cell .linuxRV a.b 160) = 16
  out : wordAt (bytes a t) (cell .linuxRV a.b 168) = tokenBase .linuxRV a.b + 16

def copyInvokeLog (b : Buffers) : List Event :=
  [⟨address b.entry 650,fetchWidth (address b.entry 650) 650,[]⟩,
   ⟨address b.entry 652,fetchWidth (address b.entry 652) 652,[]⟩]

theorem arriveCopy (e : Loaded l a) (c : Children RAMMachine)
    (h : MarkedAt l a s 650 cur wire q 2) (dst : HasWord s 10 (tokenBase .linuxRV a.b))
    (src : HasWord s 11 cur) (finish : HasWord s 24 last)
    (count : wordAt (bytes a s) (cell .linuxRV a.b 160) = 16)
    (out : wordAt (bytes a s) (cell .linuxRV a.b 168) = tokenBase .linuxRV a.b + 16) :
    ∃ t, Route engine .linuxRV a.b c ((copyInvokeLog a.b).map Observation.step) s t ∧
      CopyArrived a t cur last wire q := by
  obtain ⟨r,p⟩ := one_addi e h.pc (src := 2) (dst := 12) (by decide +kernel)
    (tokenMoveDecode9 s (e.controls _ h.pc.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.sp 160 rfl
  let u := regStep l.actualEntry 650 s 12 (cell .linuxRV a.b 160)
  have arg : HasWord u 12 (cell .linuxRV a.b 160) := word_set (validReg _ (by decide)) _
  change At (a := a) l u tokenOffset at p
  let t := callToken a u
  obtain ⟨call,pc,frame,ret⟩ := copyStep e p
  have path := r.path.append call.path
  have log : [observe (address l.actualEntry 650) 650 s] ++
      [observe (address a.b.entry tokenOffset) tokenOffset u] = copyInvokeLog a.b := by
    rw [← e.located.entry];rfl
  rw [log] at path
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧
      fetchWidth (address a.b.entry i) i ≤ 4 := by unfold fetchWidth;split <;> decide
  have scope : Scoped .linuxRV a.b (copyInvokeLog a.b) :=
    .cons (e.geometry.observed (d := 650) (by change 650 + _ ≤ 1088;have := (fw 650).2;omega)
      (fw 650).1 noAccess) (.cons (e.geometry.observed (d := 652)
        (by change 652 + _ ≤ 1088;have := (fw 652).2;omega) (fw 652).1 noAccess) .empty)
  have same : bytes a t = bytes a s := bytes_mem_congr rfl
  refine ⟨t,.block path scope,pc,frame,ret,?_,?_,?_,?_,?_,by rw [same];exact h.mem,
    ?_,?_,arg.callKeep (by decide),?_,by rw [same];exact count,by rw [same];exact out⟩
  · exact (h.sp.regKeep (by decide)).callKeep (by decide)
  · exact (h.conn.regKeep (by decide)).callKeep (by decide)
  · exact (h.cursor.regKeep (by decide)).callKeep (by decide)
  · exact (h.stop.regKeep (by decide)).callKeep (by decide)
  · exact (h.seen.regKeep (by decide)).callKeep (by decide)
  · exact (dst.regKeep (by decide)).callKeep (by decide)
  · exact (src.regKeep (by decide)).callKeep (by decide)
  · exact (finish.regKeep (by decide)).callKeep (by decide)

end Quic.TPRead.RISCV64
