import Proofs.QuicSendVNRoute
import Proofs.QuicSendVNX86Socket
import Proofs.QuicSendVNX86Resume
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}

def routeLog (base sp : Val) : List Event :=
  [⟨base+105,4,[]⟩,⟨base+109,5,[]⟩,⟨base+114,5,[]⟩] ++
    (testLog base 119 ++ saveLogAt base sp 130)

theorem route (e : Entry os base s) (h : At base s t 105)
    (ptr : t.regs.rax = (data s).slot)
    (stored : t.mem.readSize .q (spillAddress s 17) = (data s).slot)
    (sock : t.mem.readSize .q ((data s).slot+16) = s.mem.readSize .q ((pointers s).event+16)) :
    ∃ a b u, Path base t (routeLog base (s.regs.rsp-136)) a ∧
      Quic.Copy.X86_64.Executes (copyPC base) (copyLog base s ((pointers s).event+24) 24 32) a b ∧
      Path base b (resumeLog base (s.regs.rsp-136) 154) u ∧ At base s u 174 ∧
      u.mem.readSize .q (spillAddress s 17) = (data s).slot ∧
      Routed (data s) (pointers s) s.mem.read u.mem.read := by
  let z105 := t
  have pc105 : z105.rip = base+105 := h.pc
  have code := h.ready.stable.code e
  have p105 := single105 (s:=z105) code pc105 h.live
  let z109 := op105 z105
  have pc109 : z109.rip = base+109 := by
    change z105.rip+4 = _
    rw [pc105,BitVec.add_assoc];rfl
  have p109 := single109 (s:=z109) code pc109 h.live
  let z114 := op109 z109
  have pc114 : z114.rip = base+114 := by
    change z109.rip+5 = _
    rw [pc109,BitVec.add_assoc];rfl
  have p114 := single114 (s:=z114) code pc114 h.live
  let z119 := op114 z114
  have pc119 : z119.rip = base+119 := by
    change z114.rip+5 = _
    rw [pc114,BitVec.add_assoc];rfl
  have path := p105.trans (p109.trans (p114))
  have atCopy : At base s z119 119 :=
    ⟨pc119,h.live,h.df,h.sp,h.bp,h.event,h.size,h.scratch,h.node,h.ready⟩
  have dst : z119.regs.rdi = offset (data s).slot 24 := congrArg (· + 24) ptr
  have src : z119.regs.rsi = (pointers s).event+24 := congrArg (· + 24) h.event
  obtain ⟨a,b,u,p,q,r,out,_,save,bytes,keep⟩ := transfer119 e atCopy dst src (n:=32) rfl
    (h.ready.slot.routeAligned e.geometry) (h.ready.slot.route e.geometry)
  exact ⟨a,b,u,path.trans p,q,r,out,save.trans stored,
    routeBytes h.ready.slot (endian _) (endian t.mem) sock bytes keep⟩

end Quic.SendVN.X86_64
