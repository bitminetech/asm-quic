import Proofs.QuicSendVNFill
import Proofs.QuicSendVNRISCV64Nested
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

def nonce (p : Placement) (s : RAMMachine) := nonceByte (view p s).byteAt (rd p s) (pointers s)
def updated (p : Placement) (s : RAMMachine) := advanced (view p s).byteAt (rd p s) (pointers s)

structure Packet (p : Placement) (s t : RAMMachine) (i : Nat) (xs : List UInt8) : Prop where
  held : Held p s t False
  slot : readySlot p s
  reserved : Reserved (data p s) (updated p s) (view p t).byteAt (stackFree s)
  filled : Filled (data p s) (pointers s) (view p s).byteAt (view p t).byteAt i xs

structure Back (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 188
  packet : Packet p s t 0 []
  dest : HasWord t 22 ((data p s).slot+64)
  result : UInt8.ofBitVec ((view p t).byteAt ((data p s).slot+64)) = nonce p s

theorem back (e : Entry p base s perm) (h : Draw p base s t) {log : SuccessLog}
    (run : Quic.Random.RISCV64.Run p (randomPC base) t log.enter log.rounds log.leave) :
    ∃ u, DrawRun p base t log u ∧ Back p base s u := by
  obtain ⟨a,b,u,path,before,body,count,tail,after,pc,sp,regs,result,f⟩ := run
  rw [h.size] at count
  rw [h.key,h.dst,h.size] at result
  have sl := e.geometry.slot h.reserved.room
  obtain ⟨r,head,val⟩ := afterDraw e.geometry sl h.reserved h.prefixData (endian p u)
    (h.initial e) result (h.changed e f)
  have nv (j : Nat) (hj : j < 13) (v : Address) (word : HasWord t (number j) v) :
      HasWord u (number j) v :=
    (hasSaved hj).mpr ((regs j hj).trans ((hasSaved hj).mp word))
  have held : Held p s u False := ⟨sp.trans h.held.sp,nv 3 (by decide) _ h.held.header,
    nv 4 (by decide) _ h.held.size,nv 5 (by decide) _ h.held.dst,
    nv 10 (by decide) _ h.held.node,fun bad => bad.elim,h.slots e f⟩
  rw [h.link] at pc
  exact ⟨u,⟨a,b,path,before,body,count,tail,after⟩,⟨pc,h.lift e f⟩,
    ⟨held,sl,r,Filled.start head⟩,nv 7 (by decide) _ h.nonce,val⟩

#print axioms back
end Quic.SendVN.RISCV64
