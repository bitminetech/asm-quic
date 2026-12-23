import Proofs.QuicInitialKeysX86Reject
namespace Quic.InitialKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialKeys.Registered
open Quic.HkdfExtract (atByte within inside plus Delta)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


def launchLog (base : Val) (s : Cpu) := initLog base s ++
  [⟨base+34,3,[]⟩,⟨base+37,3,[]⟩,⟨base+40,5,[(.write,spot s 1936-8,8)]⟩]

structure Issued (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = childPC base
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1928
  dst : t.regs.rdi = s.regs.rsi
  cid : t.regs.rsi = s.regs.rdi
  ret : Quic.InitialDerive.X86_64.returnPC t = base+45
  fixed : Fixed s t.mem

theorem launch (e : Entry os base s) (g : Grants os base s) (ok : count s ≤ 20) :
    ∃ t, Path base s (launchLog base s) t ∧ Issued base s t := by
  obtain ⟨t,path,h⟩ := test e
  have pc : t.rip = base+34 := by rw [h.pc,if_pos ok]
  have f : Fixed s t.mem := by rw [h.mem];exact Delta.refl
  have p34 := single34 (s:=t) (f.code e) pc h.live
  let v := op34 t
  have c37 : v.rip = base+37 := by change t.rip+3 = _;rw [pc,BitVec.add_assoc];rfl
  have p37 := single37 (s:=v) (f.code e) c37 h.live
  let w := op37 v
  have c40 : w.rip = base+40 := by change v.rip+3 = _;rw [c37,BitVec.add_assoc];rfl
  have sp : w.regs.rsp = spot s 1936 := by
    change t.regs.rsp = _
    rw [h.sp];unfold spot bottom atByte;bv_omega
  have can : canonical (childPC base) = true := by
    simpa [atByte] using g.childValid 0 (by decide)
  have p40 := call40 (t:=w) (os:=os) (f.code e) c40 h.live sp can
  exact ⟨_,path.trans (p34.trans (p37.trans p40)),
    rfl,h.live,h.df,rfl,h.dst,h.cid,read_write_word _ _ _,f.write e _ (by decide)⟩

#print axioms launch
end Quic.InitialKeys.X86_64
