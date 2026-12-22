import Proofs.QuicExpandLabelX86Access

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

open Quic.HeapFree.Registered (Access)

theorem emptyAll {α : Type} {P : α → Prop} : (∀ a ∈ ([] : List α), P a) = True := by simp

theorem quietOK {w : Nat} (h : Covered base 530 a w) : BodyOK base s ⟨a,w,[]⟩ :=
  ⟨h,by simp⟩

theorem oneOK {w : Nat} {mode : Access} (h : Covered base 530 a w) (d : DataOK s mode v n) :
    BodyOK base s ⟨a,w,[(mode,v,n)]⟩ := ⟨h,by simpa using d⟩

theorem initLog_safe (e : Entry os base s) :
    Safe base s (.body (initLog base s)) := by
  simp only [Safe,List.forall_mem_cons,emptyAll,and_true,initLog,saveLog,List.cons_append,List.nil_append]
  exact ⟨oneOK (fetchOK e (i:=0) (k:=1) (by decide))
      (show DataOK s .write (s.regs.rsp - BitVec.ofNat 64 0 - 8) 8 from by
        rw [show s.regs.rsp - BitVec.ofNat 64 0 - 8 = spot s 1424 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=1) (k:=1) (by decide))
      (show DataOK s .write (s.regs.rsp - BitVec.ofNat 64 8 - 8) 8 from by
        rw [show s.regs.rsp - BitVec.ofNat 64 8 - 8 = spot s 1416 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=2) (k:=2) (by decide))
      (show DataOK s .write (s.regs.rsp - BitVec.ofNat 64 16 - 8) 8 from by
        rw [show s.regs.rsp - BitVec.ofNat 64 16 - 8 = spot s 1408 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=4) (k:=2) (by decide))
      (show DataOK s .write (s.regs.rsp - BitVec.ofNat 64 24 - 8) 8 from by
        rw [show s.regs.rsp - BitVec.ofNat 64 24 - 8 = spot s 1400 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=6) (k:=2) (by decide))
      (show DataOK s .write (s.regs.rsp - BitVec.ofNat 64 32 - 8) 8 from by
        rw [show s.regs.rsp - BitVec.ofNat 64 32 - 8 = spot s 1392 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=8) (k:=2) (by decide))
      (show DataOK s .write (s.regs.rsp - BitVec.ofNat 64 40 - 8) 8 from by
        rw [show s.regs.rsp - BitVec.ofNat 64 40 - 8 = spot s 1384 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    quietOK (fetchOK e (i:=10) (k:=7) (by decide)),
    quietOK (fetchOK e (i:=17) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=20) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=23) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=26) (k:=3) (by decide)),
    oneOK (fetchOK e (i:=29) (k:=4) (by decide))
      (show DataOK s .write (spot s 864) 8 from by
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=33) (k:=5) (by decide))
      (show DataOK s .write (spot s 864+8) 8 from by
        rw [show spot s 864+8 = spot s 872 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=38) (k:=5) (by decide))
      (show DataOK s .write (spot s 864+16) 8 from by
        rw [show spot s 864+16 = spot s 880 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    quietOK (fetchOK e (i:=43) (k:=5) (by decide)),
    oneOK (fetchOK e (i:=48) (k:=5) (by decide))
      (show DataOK s .write (spot s 864+48) 8 from by
        rw [show spot s 864+48 = spot s 912 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=53) (k:=9) (by decide))
      (show DataOK s .write (spot s 864+32) 8 from by
        rw [show spot s 864+32 = spot s 896 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=62) (k:=9) (by decide))
      (show DataOK s .write (spot s 864+40) 8 from by
        rw [show spot s 864+40 = spot s 904 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide))⟩

theorem secretLog_safe (e : Entry os base s) :
    Safe base s (.body (secretLog base s)) := by
  simp only [Safe,List.forall_mem_cons,emptyAll,and_true,secretLog]
  exact ⟨oneOK (fetchOK e (i:=71) (k:=3) (by decide))
      (show DataOK s .read (s.regs.rdi) 8 from by
        right;left
        simpa [atByte] using spanAt (i:=0) (k:=8) e.secretValid e.buffers.secret.bound (by decide)),
    oneOK (fetchOK e (i:=74) (k:=4) (by decide))
      (show DataOK s .read (s.regs.rdi+8) 8 from by
        right;left
        exact spanAt (i:=8) (k:=8) e.secretValid e.buffers.secret.bound (by decide)),
    oneOK (fetchOK e (i:=78) (k:=5) (by decide))
      (show DataOK s .write (spot s 864+56) 8 from by
        rw [show spot s 864+56 = spot s 920 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=83) (k:=5) (by decide))
      (show DataOK s .write (spot s 864+64) 8 from by
        rw [show spot s 864+64 = spot s 928 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=88) (k:=4) (by decide))
      (show DataOK s .read (s.regs.rdi+16) 8 from by
        right;left
        exact spanAt (i:=16) (k:=8) e.secretValid e.buffers.secret.bound (by decide)),
    oneOK (fetchOK e (i:=92) (k:=4) (by decide))
      (show DataOK s .read (s.regs.rdi+24) 8 from by
        right;left
        exact spanAt (i:=24) (k:=8) e.secretValid e.buffers.secret.bound (by decide)),
    oneOK (fetchOK e (i:=96) (k:=5) (by decide))
      (show DataOK s .write (spot s 864+72) 8 from by
        rw [show spot s 864+72 = spot s 936 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=101) (k:=5) (by decide))
      (show DataOK s .write (spot s 864+80) 8 from by
        rw [show spot s 864+80 = spot s 944 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    quietOK (fetchOK e (i:=106) (k:=5) (by decide)),
    oneOK (fetchOK e (i:=111) (k:=5) (by decide))
      (show DataOK s .write (spot s 864+24) 8 from by
        rw [show spot s 864+24 = spot s 888 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide))⟩

theorem formatLog_safe (e : Entry os base s) :
    Safe base s (.body (formatLog base s)) := by
  simp only [Safe,List.forall_mem_cons,emptyAll,and_true,formatLog]
  exact ⟨oneOK (fetchOK e (i:=116) (k:=5) (by decide))
      (show DataOK s .read (spot s 864+8) 8 from by
        rw [show spot s 864+8 = spot s 872 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
    quietOK (fetchOK e (i:=121) (k:=2) (by decide)),
    quietOK (fetchOK e (i:=123) (k:=3) (by decide)),
    oneOK (fetchOK e (i:=126) (k:=2) (by decide))
      (show DataOK s .write (spot s 976) 1 from by
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=128) (k:=3) (by decide))
      (show DataOK s .write (spot s 976+1) 1 from by
        rw [show spot s 976+1 = spot s 977 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    quietOK (fetchOK e (i:=131) (k:=5) (by decide)),
    oneOK (fetchOK e (i:=136) (k:=3) (by decide))
      (show DataOK s .write (spot s 976+2) 1 from by
        rw [show spot s 976+2 = spot s 978 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    quietOK (fetchOK e (i:=139) (k:=10) (by decide)),
    oneOK (fetchOK e (i:=149) (k:=4) (by decide))
      (show DataOK s .write (spot s 976+3) 8 from by
        rw [show spot s 976+3 = spot s 979 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    quietOK (fetchOK e (i:=153) (k:=4) (by decide)),
    quietOK (fetchOK e (i:=157) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=160) (k:=3) (by decide))⟩

theorem markLog_safe (e : Entry os base s) :
    Safe base s (.body (markLog base s)) := by
  simp only [Safe,List.forall_mem_cons,emptyAll,and_true,markLog]
  exact ⟨oneOK (fetchOK e (i:=233) (k:=4) (by decide))
      (show DataOK s .read (spot s 864) 8 from by
        exact loadOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=237) (k:=2) (by decide))
      (storeOK e (i:=985+labelLen s) (k:=1) (by omega) (by have := e.labels;omega)),
    quietOK (fetchOK e (i:=239) (k:=4) (by decide)),
    quietOK (fetchOK e (i:=243) (k:=3) (by decide)),
    oneOK (fetchOK e (i:=246) (k:=4) (by decide))
      (show DataOK s .read (spot s 864) 8 from by
        exact loadOK e (by decide) (by decide))⟩

theorem prepareLog_safe (e : Entry os base s) :
    Safe base s (.body (prepareLog base s)) := by
  simp only [Safe,List.forall_mem_cons,emptyAll,and_true,prepareLog]
  exact ⟨oneOK (fetchOK e (i:=320) (k:=5) (by decide))
      (show DataOK s .read (spot s 864+24) 8 from by
        rw [show spot s 864+24 = spot s 888 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=325) (k:=5) (by decide))
      (show DataOK s .write (spot s 864+104) 8 from by
        rw [show spot s 864+104 = spot s 968 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=330) (k:=9) (by decide))
      (show DataOK s .write (spot s 864+88) 8 from by
        rw [show spot s 864+88 = spot s 952 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=339) (k:=9) (by decide))
      (show DataOK s .write (spot s 864+96) 8 from by
        rw [show spot s 864+96 = spot s 960 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=348) (k:=5) (by decide))
      (show DataOK s .read (spot s 864+8) 8 from by
        rw [show spot s 864+8 = spot s 872 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=353) (k:=8) (by decide))
      (show DataOK s .write (spot s 864+192) 8 from by
        rw [show spot s 864+192 = spot s 1056 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=361) (k:=12) (by decide))
      (show DataOK s .write (spot s 864+200) 8 from by
        rw [show spot s 864+200 = spot s 1064 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=373) (k:=12) (by decide))
      (show DataOK s .write (spot s 864+408) 8 from by
        rw [show spot s 864+408 = spot s 1272 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
    quietOK (fetchOK e (i:=385) (k:=5) (by decide)),
    quietOK (fetchOK e (i:=390) (k:=5) (by decide)),
    quietOK (fetchOK e (i:=395) (k:=8) (by decide)),
    quietOK (fetchOK e (i:=403) (k:=8) (by decide)),
    quietOK (fetchOK e (i:=411) (k:=8) (by decide)),
    oneOK (fetchOK e (i:=419) (k:=5) (by decide))
      (show DataOK s .write (spot s 864-8) 8 from by
        rw [show spot s 864-8 = spot s 856 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide))⟩

theorem outLog_safe (e : Entry os base s) :
    Safe base s (.body (outLog base s)) := by
  simp only [Safe,List.forall_mem_cons,emptyAll,and_true,outLog]
  exact ⟨oneOK (fetchOK e (i:=424) (k:=5) (by decide))
      (show DataOK s .read (spot s 864+16) 8 from by
        rw [show spot s 864+16 = spot s 880 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
    quietOK (fetchOK e (i:=429) (k:=8) (by decide)),
    oneOK (fetchOK e (i:=437) (k:=5) (by decide))
      (show DataOK s .read (spot s 864+8) 8 from by
        rw [show spot s 864+8 = spot s 872 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide))⟩

theorem popLog_safe (e : Entry os base s) :
    Safe base s (.body (popLog base s.regs.rsp)) := by
  simp only [Safe,List.forall_mem_cons,emptyAll,and_true,popLog]
  exact ⟨quietOK (fetchOK e (i:=512) (k:=7) (by decide)),
    oneOK (fetchOK e (i:=519) (k:=2) (by decide))
      (show DataOK s .read (s.regs.rsp-48) 8 from by
        rw [show s.regs.rsp-48 = spot s 1384 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=521) (k:=2) (by decide))
      (show DataOK s .read (s.regs.rsp-40) 8 from by
        rw [show s.regs.rsp-40 = spot s 1392 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=523) (k:=2) (by decide))
      (show DataOK s .read (s.regs.rsp-32) 8 from by
        rw [show s.regs.rsp-32 = spot s 1400 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=525) (k:=2) (by decide))
      (show DataOK s .read (s.regs.rsp-24) 8 from by
        rw [show s.regs.rsp-24 = spot s 1408 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=527) (k:=1) (by decide))
      (show DataOK s .read (s.regs.rsp-16) 8 from by
        rw [show s.regs.rsp-16 = spot s 1416 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=528) (k:=1) (by decide))
      (show DataOK s .read (s.regs.rsp-8) 8 from by
        rw [show s.regs.rsp-8 = spot s 1424 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
    oneOK (fetchOK e (i:=529) (k:=1) (by decide))
      (show DataOK s .read (s.regs.rsp) 8 from by
        rw [show s.regs.rsp = spot s 1432 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide))⟩

theorem checkLog163_safe (e : Entry os base s) :
    Safe base s (.body (checkLog163 base)) := by
  simp only [Safe,List.forall_mem_cons,emptyAll,and_true,checkLog163]
  exact ⟨quietOK (fetchOK e (i:=163) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=166) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=169) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=172) (k:=2) (by decide))⟩

theorem checkLog250_safe (e : Entry os base s) :
    Safe base s (.body (checkLog250 base)) := by
  simp only [Safe,List.forall_mem_cons,emptyAll,and_true,checkLog250]
  exact ⟨quietOK (fetchOK e (i:=250) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=253) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=256) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=259) (k:=2) (by decide))⟩

theorem checkLog442_safe (e : Entry os base s) :
    Safe base s (.body (checkLog442 base)) := by
  simp only [Safe,List.forall_mem_cons,emptyAll,and_true,checkLog442]
  exact ⟨quietOK (fetchOK e (i:=442) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=445) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=448) (k:=3) (by decide)),
    quietOK (fetchOK e (i:=451) (k:=2) (by decide))⟩

end Quic.ExpandLabel.X86_64
