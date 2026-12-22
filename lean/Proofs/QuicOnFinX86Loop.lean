import Proofs.QuicOnFinX86Copy
namespace Quic.OnFin.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


theorem iteration (e : Entry os base s) (r : Ready base s t i) (hi : i < 32)
    (ok : length (pointers base s) = 32) :
    ∃ u, Path base t (stepLog base s.regs.rsp s.regs.rdi i) u ∧ Ready base s u (i+1) := by
  have pc : t.rip = base+112 := by rw [r.pc,if_pos hi]
  have code := r.stable.code e
  have p := single112 code pc r.live
  rw [r.wire,r.index] at p
  let b := op112 t
  have pb : b.rip = base+117 := by change t.rip+5 = _;rw [pc,BitVec.add_assoc];rfl
  have addr : b.regs.rsp+b.regs.rcx+64 = atByte (s.regs.rsp-104) i := by
    change t.regs.rsp+t.regs.rcx+64 = _
    have off : s.regs.rsp-168+64 = s.regs.rsp-104 := by
      rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    rw [r.sp,r.index,BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 i),
      ← BitVec.add_assoc,off];rfl
  have q := single117 (s:=b) code pb r.live
  rw [addr] at q
  let c := op117 b
  have mem : c.mem = copyByte s t i := by
    change t.mem.writeSize .b (b.regs.rsp+b.regs.rcx+64)
      (Value.trunc .b (Value.trunc .b (t.mem.readSize .b (t.regs.rdi+t.regs.rcx)))) = _
    rw [addr,r.wire,r.index];rfl
  have st : Stable s c.mem := mem.symm ▸ copyStable e r hi
  have pc' : c.rip = base+122 := by change b.rip+5 = _;rw [pb,BitVec.add_assoc];rfl
  have j := single122 (s:=c) (st.code e) pc' r.live
  let d := op122 c
  have pd : d.rip = base+125 := by change c.rip+3 = _;rw [pc',BitVec.add_assoc];rfl
  have inc : d.regs.rcx = BitVec.ofNat 64 (i+1) := by
    change t.regs.rcx+1 = _
    rw [r.index,BitVec.ofNat_add];rfl
  have k := single125 (s:=d) (st.code e) pd r.live
  let f := op125 d
  have pf : f.rip = base+129 := by change d.rip+4 = _;rw [pd,BitVec.add_assoc];rfl
  have l := single129 (s:=f) (st.code e) pf r.live
  have flag : Cc.b.eval f.flags = decide (i+1 < 32) := by
    change Cc.b.eval (Flags.sub .q d.regs.rcx 32 d.flags) = _
    rw [lessFlag,inc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    simp <;> omega
  have fall : f.rip+2#64 = base+131 := by rw [pf,BitVec.add_assoc];rfl
  have taken : f.rip+2#64+(-19) = base+112 := by rw [fall,BitVec.add_assoc];rfl
  have valid : canonical (base+112) = true := e.codeValid 112 (by decide)
  let u := {f with rip := base+(if i+1 < 32 then 112 else 131)}
  have eq : op129 f = u := by
    by_cases h : i+1 < 32
    · simp only [op129,flag,decide_eq_true h,if_true,Cpu.setRipChecked,taken,valid,u,if_pos h]
    · simp only [op129,flag,decide_eq_false h,Bool.false_eq_true,if_false,fall,u,if_neg h]
  rw [eq] at l
  refine ⟨u,p.trans (q.trans (j.trans (k.trans l))),rfl,r.live,r.forward,r.sp,r.wire,r.output,inc,
    st,?_,?_,?_⟩
  · exact show Quic.FinishedMac.Outside (bottom s) 2000 s.mem.read c.mem.read by
      rw [mem];exact copyFrame e r hi
  · have h := copyMac e r hi
    rw [← mem] at h
    exact h
  · intro n hn
    have h := copied e r hi ok hn
    rw [← mem] at h
    exact h

def copyLog (base sp wire : Val) : Nat → List Event
  | 0 => []
  | i+1 => copyLog base sp wire i ++ stepLog base sp wire i

theorem copyLength (base sp wire : Val) (n : Nat) :
    (copyLog base sp wire n).length = 5*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copyLog,List.length_append,ih];rfl

theorem copyWire (e : Entry os base s) (r : Ready base s t 0)
    (ok : length (pointers base s) = 32) (n : Nat) (le : n ≤ 32) :
    ∃ u, Path base t (copyLog base s.regs.rsp s.regs.rdi n) u ∧ Ready base s u n := by
  induction n with
  | zero => exact ⟨t,.done _,r⟩
  | succ n ih =>
    obtain ⟨v,path,ready⟩ := ih (by omega)
    obtain ⟨u,last,done⟩ := iteration e ready le ok
    exact ⟨u,path.trans last,done⟩

#print axioms copyWire
end Quic.OnFin.X86_64
