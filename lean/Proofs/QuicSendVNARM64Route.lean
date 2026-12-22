import Proofs.QuicSendVNRoute
import Proofs.QuicSendVNARM64Socket
import Proofs.QuicSendVNARM64Transfer
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

def routeLog (base sp : Address) : List Event :=
  [⟨base+112,4,[]⟩,⟨base+116,4,[]⟩,⟨base+120,4,[]⟩] ++
    (saveLog base sp 31 ++ testLog base 34 ++ enterLog base 37)

theorem route (e : Entry os base s) (h : At base s t 112)
    (ptr : reg t 22 = (data s).slot)
    (sock : t.mem.read64 ((data s).slot+16) = s.mem.read64 ((pointers s).event+16)) :
    ∃ a b u, Path base t (routeLog base (stack s)) a ∧
      Quic.Copy.ARM64.Executes (copyPC base) (copyLog base s ((pointers s).event+24) 24 32) a b ∧
      Path base b (resumeLog base (stack s) 39) u ∧ At base s u 212 ∧
      reg u 22 = (data s).slot ∧ Routed (data s) (pointers s) s.mem.read8 u.mem.read8 := by
  let z28 := t
  have pc28 : z28.pc = base+112 := h.pc
  have code := h.ready.stable.code e
  have p28 := one (s:=z28) (k:=28) code (by decide) pc28 h.live dec28
    (op28_eq _ _)
  let z29 := op28 z28
  have pc29 : z29.pc = base+116 := by
    change z28.pc+4 = _
    rw [pc28,BitVec.add_assoc];rfl
  have p29 := one (s:=z29) (k:=29) code (by decide) pc29 h.live dec29
    (op29_eq _ _)
  let z30 := op29 z29
  have pc30 : z30.pc = base+120 := by
    change z29.pc+4 = _
    rw [pc29,BitVec.add_assoc];rfl
  have p30 := one (s:=z30) (k:=30) code (by decide) pc30 h.live dec30
    (op30_eq _ _)
  let z31 := op30 z30
  have pc31 : z31.pc = base+124 := by
    change z30.pc+4 = _
    rw [pc30,BitVec.add_assoc];rfl
  have path := p28.trans (p29.trans (p30))
  have atCopy : At base s z31 124 := ⟨pc31,h.live,h.sp,h.header,h.size,h.event,h.scratch,h.node,h.ready⟩
  have dst : reg z31 0 = offset (data s).slot 24 := congrArg (· + 24) ptr
  have src : reg z31 1 = (pointers s).event+24 := congrArg (· + 24) h.event
  have read : Readable s.mem ((pointers s).event+24) 32 := by
    intro i j hi
    change s.mem.canRead (offset (offset (pointers s).event 24) i) j = true
    rw [plus];exact e.eventRead _ _ (by omega)
  obtain ⟨a,b,u,p,q,r,out,_,slot,_,bytes,keep⟩ := transfer31 e atCopy dst src (n:=32) rfl ptr
    (h.ready.slot.routeAligned e.geometry) (h.ready.slot.route e.geometry) read
  exact ⟨a,b,u,path.trans p,q,r,out,slot,
    routeBytes h.ready.slot (endian _) (endian t.mem) sock bytes keep⟩

end Quic.SendVN.ARM64
