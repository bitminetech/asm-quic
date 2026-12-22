import Expected.QuicRandomX86Outcome
import Proofs.QuicRandomX86Prefix
import Proofs.QuicRandomX86Scalar
import Proofs.QuicRandomMemory
import Proofs.QuicRandomLoop
namespace Quic.Random.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Random.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {m l : Mem} {p : Val} {i j : Nat}

theorem ctrNat (e : Entry win base s) : (counter s).toNat = (key s).toNat+32 :=
  offset_nat (key s) 32 (by have := e.keyEnd;omega)

theorem counterIn (e : Entry win base s) (h : ¬ counterFree s p) : Native.inside p (key s) 40 := by
  unfold counterFree outside at h
  rw [ctrNat e] at h
  unfold Native.inside
  omega

theorem inDst (h : ¬ dstFree s p) : Native.inside p (dst s) (size s) := by
  unfold dstFree outside at h
  unfold Native.inside
  omega

theorem inStack (e : Entry win base s) (busy : ¬stackFree s p) : counterFree s p ∧ dstFree s p := by
  constructor
  · exact Classical.byContradiction fun hit => busy (e.separate _ (counterIn e hit)).1
  · exact Classical.byContradiction fun hit => busy (e.dstSeparate _ (inDst hit)).1

theorem dstNat (e : Entry win base s) (hi : i < size s) :
    (offset (dst s) i).toNat = (dst s).toNat+i := offset_nat _ _ (by have := e.dstEnd;omega)

theorem keyNat (e : Entry win base s) (hi : i < 40) :
    (offset (key s) i).toNat = (key s).toNat+i := offset_nat _ _ (by have := e.keyEnd;omega)

theorem Stable.away (h : Stable s m) (e : Entry win base s)
    (sp : outside p (s.regs.rsp.toNat-712) 712) (ctr : counterFree s p) (dst : dstFree s p) :
    m.read p = s.mem.read p := by
  have lo := e.stackLower
  refine (h _ ?_ ctr dst).trans (prologueAway e 6 (by decide) ?_)
  all_goals unfold scratchFree outside at * <;> omega

theorem Stable.freeRead (h : Stable s m) (e : Entry win base s) (hp : free s p) :
    m.read p = s.mem.read p := by
  have sep := hp.1
  apply h.away e _ hp.2.1 hp.2.2
  unfold stackFree outside at sep
  unfold outside;omega

theorem Stable.code (h : Stable s t.mem) (e : Entry win base s) :
    readsImage t.mem.read base (text win) := imageKept e (fun _ hp => h.freeRead e hp)

theorem Stable.keyRead (h : Stable s m) (e : Entry win base s) (hi : i < 32) :
    m.read (offset (key s) i) = s.mem.read (offset (key s) i) := by
  have k := keyNat e (i:=i) (by omega)
  have sep := e.separate (offset (key s) i) (by unfold Native.inside;omega)
  refine h.freeRead e ⟨sep.1,?_,sep.2.1⟩
  unfold counterFree outside
  rw [ctrNat e];omega

theorem Stable.keyBytes (h : Stable s m) (e : Entry win base s) :
    collect m.read (key s) 32 = collect s.mem.read (key s) 32 := by
  apply List.map_congr_left
  intro i hi
  rw [h.keyRead e (List.mem_range.mp hi)]

theorem Stable.spill (h : Stable s m) (e : Entry win base s) (hi : i ≤ 6) :
    m.readSize .q (spillAddress s i) = (spills s 6).readSize .q (spillAddress s i) := by
  apply read_word_unchanged
  intro j hj
  have k := slotByte e (n:=i) (by omega) hj
  have lo := e.stackLower
  have grants := inStack (p:=spillAddress s i + BitVec.ofNat 64 j) e (by unfold stackFree outside;omega)
  exact h _ (by unfold scratchFree outside;omega) grants.1 grants.2

theorem Stable.stack (h : Stable s m) (e : Entry win base s) :
    (∀ i < 6, m.readSize .q (spillAddress s (i+1)) = s.regs.get (spillRegister i)) ∧
    m.readSize .q s.regs.rsp = returnPC s := by
  refine ⟨fun i hi => (h.spill e (i:=i+1) hi).trans (savedWord e 6 (by decide) hi),?_⟩
  have k := h.spill e (i:=0) (by decide)
  simp [spillAddress] at k
  refine k.trans ?_
  apply read_word_unchanged
  intro j hj
  apply prologueAway e 6 (by decide)
  have := e.stackLower
  have := e.stackUpper
  unfold outside
  rw [offset_nat _ _ (by omega)]
  omega

end Quic.Random.X86_64
