import Proofs.QuicInitialKeysARM64Reject
namespace Quic.InitialKeys.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}



def launchLog (base : Address) (s : State) := initLog base s ++
  [⟨base+52,4,[]⟩,⟨base+56,4,[]⟩,⟨base+60,4,[]⟩]

structure Issued (base : Address) (s t : State) : Prop where
  pc : t.pc = childPC base
  live : t.status = .Running
  sp : t.sp = stack s
  dst : reg t 0 = reg s 1
  cid : reg t 1 = reg s 0
  ret : reg t 30 = base+64
  fixed : Local s t.mem

theorem launch (e : Entry os base s) (ok : count s ≤ 20) :
    ∃ t, Path (win os) base s (launchLog base s) t ∧ Issued base s t := by
  obtain ⟨t,path,h⟩ := test e
  have pc : t.pc = base+52 := by rw [h.pc,if_pos ok]
  have f : Local s t.mem := by rw [h.mem];exact initial e
  have p13 := one (s:=t) (k:=13) (f.code e) (by decide) pc h.live (dec13 (win os)) (op13_eq _ _)
  let v := op13 t
  have c14 : v.pc = base+56 := by change t.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have p14 := one (s:=v) (k:=14) (f.code e) (by decide) c14 h.live (dec14 (win os)) (op14_eq _ _)
  let w := op14 v
  have c15 : w.pc = base+60 := by change v.pc+4 = _;rw [c14,BitVec.add_assoc];rfl
  have p15 := one (s:=w) (k:=15) (f.code e) (by decide) c15 h.live (dec15 (win os)) (op15_eq _ _)
  refine ⟨_,path.trans (p13.trans (p14.trans p15)),?_,h.live,h.sp,h.dst,h.cid,?_,f⟩
  · change w.pc+36 = _
    rw [c15,BitVec.add_assoc];rfl
  · change w.pc+4 = _
    rw [c15,BitVec.add_assoc];rfl

#print axioms launch
end Quic.InitialKeys.ARM64
