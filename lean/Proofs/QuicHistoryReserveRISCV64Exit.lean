import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Reload
noncomputable section
namespace Quic.HistoryReserve.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

open Quic.CloseTimer.RISCV64 (add_immediate)
open Sail.ConcurrencyInterfaceV1.PreSail

def exitEvents (k : Public) :=
  [cpu k 318 [(.read,(frame k.b).base,8)],
       cpu k 320 [(.read,(Offset (frame k.b).base 8),8)],
       cpu k 322 [(.read,(Offset (frame k.b).base 16),8)],
       cpu k 324 [(.read,(Offset (frame k.b).base 24),8)],
       cpu k 326 [(.read,(Offset (frame k.b).base 32),8)],
       cpu k 328 [(.read,(Offset (frame k.b).base 40),8)],
       cpu k 330 [(.read,(Offset (frame k.b).base 48),8)],
       cpu k 332 [(.read,(Offset (frame k.b).base 56),8)],
       cpu k 334 [(.read,(Offset (frame k.b).base 64),8)],
       cpu k 336 [(.read,(Offset (frame k.b).base 72),8)],
       cpu k 338 [(.read,(Offset (frame k.b).base 80),8)],
       cpu k 340 [(.read,(Offset (frame k.b).base 88),8)],
       cpu k 342 [(.read,(Offset (frame k.b).base 96),8)],
       cpu k 344 [],
       cpu k 346 []]

theorem linkAligned (c : Call) : Sail.BitVec.access c.g.d.b.ret 0 = 0#1 := by
  have h := c.loaded.entry.loaded
  rw [h.resume,c.g.d.load.callIdentity,h.call,c.g.d.load.elfFixed (Or.inr (Or.inr rfl))]
  decide +kernel

def unwound (c : Call) (s : RAMMachine) :=
  setReg (setReg (phase c s 346) .x2 c.g.d.b.sp) .PC (Offset c.g.d.b.entry 346)

def returnedTo (c : Call) (s : RAMMachine) :=
  setReg (setReg (phase c (unwound c s) 348) .nextPC c.g.d.b.ret) .PC c.g.d.b.ret

theorem deallocate {data : Bytes} (h : At c data 344 s) :
    Route c s [cpu c.g.d.key 344 []] (unwound c s) ∧ stable c.g (unwound c s) := by
  let q := phase c s 346
  have rd : (rX_bits (.Regidx 2)).run q = .ok (frame c.g.d.b).base q := by
    have sp : q.regs.get? .x2 = some (frame c.g.d.b).base := (read_put_other _ _ _ _ (by decide)).trans h.1.sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x2 _ sp]
  have top : (frame c.g.d.b).base + ((144 : BitVec 12)).signExtend 64 = c.g.d.b.sp := by
    change c.g.d.b.sp - 144#64 + 144#64 = _
    bv_omega
  refine ⟨tick (c := c) (i := 344) (t := setReg q .x2 c.g.d.b.sp) 120 (by decide) rfl
    (by decide) h.2 h.1.stable 346 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate 144 (.Regidx 2) (.Regidx 2) _ rd (by change (wX_bits (.Regidx 2) ((frame c.g.d.b).base + ((144 : BitVec 12)).signExtend 64)).run q = _;rw [top];rfl)
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 346).stable.set .x2 _ (by simp [saved])).set .PC _ (by simp [scratch])

theorem exitTail {data : Bytes} (h : At c data 344 s) (regs : Restored c s) :
    Route c s [cpu c.g.d.key 344 [],cpu c.g.d.key 346 []] (returnedTo c s) ∧ ABI c (returnedTo c s) := by
  obtain ⟨p,f⟩ := deallocate h
  let b := unwound c s
  let q := phase c b 348
  have st : stable c.g q := f.set .nextPC _ (by simp [scratch])
  have link : s.regs.get? .x1 = some c.g.d.b.ret :=
    (regs _ (by simp [saved]) (by decide)).trans c.loaded.link
  have ra : q.regs.get? .x1 = some c.g.d.b.ret := by
    simp (config := {decide := true}) [q,b,unwound,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,link]
  obtain ⟨_,zca,lpad,_⟩ := c.loaded.live _ st
  refine ⟨p.cons (tick (c := c) (i := 346) (t := setReg q .nextPC c.g.d.b.ret)
    121 (by decide) rfl (by decide) (read_put _ _ _) f 348 (by decide +kernel)
    c.g.d.b.ret rfl ?_ ?_ (read_put _ _ _)),read_put _ _ _,?_⟩
  · intro op hit;cases hit
  · exact run_link_return q _ (Offset c.g.d.b.entry 348) ra (read_put _ _ _) (linkAligned c) zca lpad
  · intro r nr
    have pc : r ≠ .PC := fun eq => nr (eq.symm ▸ (by simp [scratch] : scratch .PC))
    have npc : r ≠ .nextPC := fun eq => nr (eq.symm ▸ (by simp [scratch] : scratch .nextPC))
    by_cases sp : r = .x2
    · subst r
      simp (config := {decide := true}) [returnedTo,unwound,phase,setReg,Quic.RISCV64.LinuxRAM.put,
        Std.ExtDHashMap.get?_insert,c.loaded.sp]
    · have kept : s.regs.get? r = c.g.s.regs.get? r := by
        by_cases inSet : r ∈ saved
        · exact regs _ inSet sp
        · exact (h.1.stable.1 _ nr inSet).symm
      unfold returnedTo unwound phase setReg
      simp only [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ npc,read_put_other _ _ _ _ sp,kept]

theorem exitBlock {data : Bytes} {status : Nat} (h : At c data 318 s)
    (value : s.regs.get? .x10 = some (BitVec.ofNat 64 status)) :
    ∃ t, Invariant c (.returned status) data t ∧ Route c s (exitEvents c.g.d.key) t := by
  obtain ⟨a,ha,ra,va,first⟩ := reload h
  obtain ⟨path,abi⟩ := exitTail ha ra
  refine ⟨returnedTo c a,⟨abi,ha.1.frame,?_,ha.1.view.state⟩,.append first path⟩
  simp (config := {decide := true}) [returnedTo,unwound,phase,setReg,Quic.RISCV64.LinuxRAM.put,
    Std.ExtDHashMap.get?_insert,va,value]
end Quic.HistoryReserve.RVBody
