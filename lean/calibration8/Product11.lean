import FixtureData
import FixtureTactic
open TwoBasisV2
namespace ActualV2
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem strictProduct11 : checkLeafB2 p b11 prices11=true := by
  useFuelSort
  rfl
end ActualV2
