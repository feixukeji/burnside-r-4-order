import SlideData
namespace Br4.Slide
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem checked : paired 24 rows = true := by decide +kernel
end Br4.Slide
