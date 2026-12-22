import Proofs.QuicExpandLabelX86Prepare

namespace Quic.ExpandLabel.X86_64
open Quic.HkdfExtract
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.ExpandLabel.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {dst : Val} {pc : Nat}

theorem Effect.resumed (e : Entry os base s) (c : Called os base s t)
    (eff : Effect (bottom s) t u (parameters s)) : At base s u 424 ∧ Meta s u.mem := by
  have st := e.area.stack
  have same : Same s t.mem u.mem 864 24 := by
    intro p hp
    apply eff.frame
    rw [within,st.index (by decide)] at hp
    unfold OutOfScope within
    rw [st.index (by decide),st.index (by decide)]
    omega
  refine ⟨⟨eff.pc.trans c.ret,eff.live,eff.direction,eff.sp,?_⟩,c.fields.keep e same⟩
  intro p off
  refine (eff.frame _ ?_).trans (c.fixed p off)
  rw [within,st.index (by decide)] at off
  unfold OutOfScope within
  rw [st.index (by decide),st.index (by decide)]
  omega

def outLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+424,5,[(.read,spot s 864+16,8)]⟩,
   ⟨base+429,8,[]⟩,
   ⟨base+437,5,[(.read,spot s 864+8,8)]⟩]

theorem outPath (e : Entry os base s) (h : At base s t 424) (fields : Meta s t.mem) :
    ∃ u, Path base t (outLog base s) u ∧
      Armed base s u (spot s 1296) s.regs.r10 s.regs.r9.toNat 442 ∧ u.mem = t.mem := by
  let z424 := t
  have pc424 : z424.rip = base+424 := h.pc
  have sp := h.sp
  have f424 := h.fixed
  have p424 := single424 (s:=z424) (f424.code e) pc424 h.live
  have sp424 : z424.regs.rsp = spot s 864 := sp
  rw [sp424] at p424
  let z429 := op424 z424
  have pc429 : z429.rip = base+429 := by
    change z424.rip+5 = _
    rw [pc424,BitVec.add_assoc];rfl
  have p429 := single429 (s:=z429) (f424.code e) pc429 h.live
  let z437 := op429 z429
  have pc437 : z437.rip = base+437 := by
    change z429.rip+8 = _
    rw [pc429,BitVec.add_assoc];rfl
  have p437 := single437 (s:=z437) (f424.code e) pc437 h.live
  have sp437 : z437.regs.rsp = spot s 864 := sp
  rw [sp437] at p437
  let z442 := op437 z437
  have pc442 : z442.rip = base+442 := by
    change z437.rip+5 = _
    rw [pc437,BitVec.add_assoc];rfl
  refine ⟨_,p424.trans (p429.trans (p437)),⟨⟨pc442,h.live,h.df,sp,f424⟩,?_,?_,?_⟩,rfl⟩
  · change t.mem.readSize .q (t.regs.rsp+16) = _
    rw [sp,show spot s 864+16 = spot s 880 from plus (bottom s) 864 16,fields.dst]
  · change t.regs.rsp+432 = _
    rw [sp];exact plus _ _ 432
  · change t.mem.readSize .q (t.regs.rsp+8) = _
    rw [sp,show spot s 864+8 = spot s 872 from plus (bottom s) 864 8,fields.len,
      BitVec.ofNat_toNat,BitVec.setWidth_eq]

def endLog (base : Val) (s : Cpu) :=
  Segment.body (outLog base s) ::
    (selectLog442 base s (spot s 1296) s.regs.r10 s.regs.r9.toNat ++ [.body (popLog base s.regs.rsp)])

theorem ended (e : Entry os base s) (c : Called os base s t)
    (eff : Effect (bottom s) t u (parameters s)) :
    ∃ v, Outer base u (endLog base s) v ∧ Exit s v := by
  obtain ⟨site,fields⟩ := eff.resumed e c
  obtain ⟨z,p,arm,mem⟩ := outPath e site fields
  obtain ⟨w,q,d⟩ := select442 e arm (outbound e)
  have a := d.after
  have back : Back base s w := by
    refine ⟨a.pcEq,a.live,?_,a.stable⟩
    rw [a.sp];unfold spot atByte bottom;bv_omega
  obtain ⟨v,r,same,sp,pc,live,regs,rax,df⟩ := restorePath e back
  refine ⟨v,.cons (.body p) (q.trans (.cons (.body r) (.done _))),sp,pc,live,regs,
    df.trans a.df,rax.trans d.endPtr,?_,?_⟩
  · intro i hi
    change (reference (parameters s))[i]? = some (UInt8.ofBitVec (v.mem.read (atByte s.regs.r10 i)))
    rw [same,d.data i hi,mem,plus]
    exact eff.result i hi
  · intro x off out
    have st := e.area.stack
    have away : untouched s x := by
      unfold untouched
      rw [within,within,st.index (by decide),st.index (by decide)]
      unfold within at off
      omega
    have fixed := arm.atSite.fixed
    rw [same,d.frame x away out,fixed x (by rw [within,st.index (by decide)];unfold within at off;omega)]
    apply prologueAway e 6 (by decide)
    rw [within,e.low] at off
    unfold outside
    omega

#print axioms ended
end Quic.ExpandLabel.X86_64
