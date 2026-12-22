import Proofs.QuicRandomX86Inputs
namespace Quic.Random.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Random.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {off n k i j : Nat} {v : Cpu} {m l : Mem} {p x : Val}

theorem ctrOther (e : Entry win base s) (sep : counterFree s p) :
    (m.writeSize .q (counter s) x).read p = m.read p := by
  apply writeN_outside
  intro j hj same
  change j < 8 at hj
  have limit := e.keyEnd
  have eq := ctrNat e
  unfold counterFree outside at sep
  rw [same,offset_nat _ _ (by omega)] at sep
  omega

theorem slotBusy (e : Entry win base s) (hi : i ≤ 26) (hj : j < 8) :
    ¬stackFree s (spillAddress s i + BitVec.ofNat 64 j) := by
  have k := slotByte e hi hj
  have := e.stackLower
  unfold stackFree outside;omega

theorem outputFree (e : Entry win base s) (hit : ¬dstFree s p) :
    stackFree s p ∧ counterFree s p :=
  ⟨(e.dstSeparate _ (inDst hit)).1,Classical.byContradiction fun bad =>
    hit (e.separate _ (counterIn e bad)).2.1⟩

theorem ctrByte (e : Entry win base s) (hi : i < 8) :
    stackFree s (counter s + BitVec.ofNat 64 i) := by
  have lim := e.keyEnd
  have k := ctrNat e
  exact (e.separate _ (by unfold Native.inside;rw [offset_nat _ _ (by omega)];omega)).1

structure Advanced (s t : Cpu) (m : Mem) : Prop where
  stable : Stable s m
  same : SameOutput s t m
  count : m.readSize .q (counter s) = t.mem.readSize .q (counter s)+1

theorem Advanced.keep (h : Advanced s t m) (e : Entry win base s)
    (equal : ∀ p, scratchFree s p → l.read p = m.read p) : Advanced s t l := by
  refine ⟨fun p hp hc hd => (equal _ hp).trans (h.stable _ hp hc hd),?_,?_⟩
  · intro p hp
    exact (equal _ (scratch (outputFree e hp).1)).trans (h.same _ hp)
  · refine Eq.trans ?_ h.count
    exact read_word_unchanged _ (fun _ hi => equal _ (scratch (ctrByte e hi)))

structure Ready (s t : Cpu) (m : Mem) : Prop extends Advanced s t m where
  placed : Placed s t m 8

theorem advance (e : Entry win base s) (h : Stage s t m 8) :
    Ready s t (m.writeSize .q (counter s) (t.mem.readSize .q (counter s)+1)) := by
  refine ⟨⟨?_,?_,read_write_word _ _ _⟩,?_⟩
  · intro p sp hc hd
    rw [ctrOther e hc,h.stable _ sp hc hd]
  · intro p hp
    obtain ⟨sp,hc⟩ := outputFree e hp
    rw [ctrOther e hc,h.outside _ sp]
  · intro i hi
    refine Eq.trans ?_ (h.placed _ hi)
    apply read_word_unchanged
    intro j hj
    exact ctrOther e (inStack e (slotBusy e (by omega) hj)).1

theorem Ready.call (h : Ready s t m) (e : Entry win base s) (x : Val) :
    Ready s t (m.writeSize .q (spillAddress s 26) x) := by
  refine ⟨h.toAdvanced.keep e (fun _ hp => scratchWrite e (by decide) (by decide) hp),?_⟩
  intro i hi
  rw [read_other_word e _ _ (by omega) (by decide) (by omega)]
  exact h.placed i hi

structure Incremented (base : Val) (s t u : Cpu) : Prop where
  pc : u.rip = base+129
  live : u.ms = none
  df : u.flags.df = false
  sp : u.regs.rsp = s.regs.rsp-200
  node : u.regs.r15 = s.regs.r15
  cursor : u.regs.rbp = t.regs.rbp
  count : u.regs.r12 = t.regs.r12
  data : Ready s t u.mem

theorem increment (e : Entry win base s) (h : At base s t u 119 8)
    (read : u.regs.rax = t.mem.readSize .q (counter s)) :
    ∃ v, Path base u [⟨base+119,3,[]⟩,⟨base+122,7,[(.write,counter s,8)]⟩] v ∧
      Incremented base s t v := by
  have code := h.data.stable.code e
  have pc : u.rip = base+119 := h.pc
  have p := single119 code pc h.live
  have pc' : (op119 u).rip = base+122 := by change u.rip+3 = _;rw [pc,BitVec.add_assoc];rfl
  have q := single122 (s:=op119 u) code pc' h.live
  have addr : (op119 u).regs.r15+256 = counter s := by
    change u.regs.r15+256 = _
    rw [h.node,counter,key,BitVec.add_assoc];rfl
  rw [addr] at q
  refine ⟨_,p.trans q,⟨?_,h.live,h.df,h.sp,h.node,h.cursor,h.count,?_⟩⟩
  · change (op119 u).rip+7 = _
    rw [pc',BitVec.add_assoc];rfl
  · change Ready s t (u.mem.writeSize .q ((op119 u).regs.r15+256) (u.regs.rax+1))
    rw [addr,read]
    exact advance e h.data

end Quic.Random.X86_64
